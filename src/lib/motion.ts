import { spot } from "./pool";

type Dot = { x: number; y: number; vx: number; vy: number; wait: number; pop: number };
type Gone = { x: number; y: number; vx: number; vy: number; fall: number; life: number };

const BLEED = 150; // room around the 1000 x 1000 pool for dots to fly in and out
const REACH = 120; // how far the cursor pushes

/**
 * Draws the pool on `canvas` with every lamport moving on its own. The black dots
 * drift and give way to the cursor. The first `mine` dots swell under it but never move:
 * that is the point.
 */
export function animate(canvas: HTMLCanvasElement, start: { total: number; mine: number }) {
  const ctx = canvas.getContext("2d")!;
  const css = getComputedStyle(document.documentElement);
  let ink = "";
  let blue = "";
  const paint = () => ([ink, blue] = ["--ink", "--mine"].map((v) => css.getPropertyValue(v)));
  paint();
  new MutationObserver(paint).observe(document.documentElement, { attributeFilter: ["class"] });
  let { mine } = start;
  let gone: Gone[] = [];
  const at = (i: number, total: number): Dot => {
    const [x, y] = spot(i, total);
    return { x, y, vx: 0, vy: 0, wait: 0, pop: 0 };
  };
  const live = Array.from({ length: start.total }, (_, i) => at(i, start.total));
  // where the pointer is, and a softer copy that trails it and fades in and out
  const pointer = { x: 0, y: 0, on: false };
  const cursor = { x: 0, y: 0, force: 0 };
  let scale = 1;
  let last = 0;
  let clock = 0;
  let frame = 0;

  function tick(now: number) {
    frame = requestAnimationFrame(tick);
    const dt = Math.min((now - last) / 1000, 1 / 30);
    last = now;
    clock += dt;
    const swell = Math.min(clock / 1.5, 1); // ease in from the still picture already on the page

    if (pointer.on && cursor.force < 0.02) [cursor.x, cursor.y] = [pointer.x, pointer.y];
    const follow = 1 - Math.exp(-14 * dt);
    cursor.x += (pointer.x - cursor.x) * follow;
    cursor.y += (pointer.y - cursor.y) * follow;
    cursor.force += (Number(pointer.on) - cursor.force) * (1 - Math.exp(-7 * dt));

    ctx.setTransform(scale, 0, 0, scale, BLEED * scale, BLEED * scale);
    ctx.clearRect(-BLEED, -BLEED, 1000 + 2 * BLEED, 1000 + 2 * BLEED);

    ctx.fillStyle = ink;
    ctx.beginPath();
    for (let i = live.length - 1; i >= 0; i--) {
      // blue last, so nothing ever covers it
      if (i === mine - 1) {
        ctx.fill();
        ctx.fillStyle = blue;
        ctx.beginPath();
      }
      const d = live[i];
      if ((d.wait -= dt) > 0) continue;
      const [hx, hy] = spot(i, live.length);
      let fx = (hx - d.x) * 70;
      let fy = (hy - d.y) * 70;
      let [x, y, r] = [0, 0, 7.5];
      const [dx, dy] = [d.x - cursor.x, d.y - cursor.y];
      const near = Math.hypot(dx, dy) || 1;
      const touch = near < REACH ? (1 - near / REACH) * cursor.force : 0;
      if (i < mine) {
        r += touch * touch * (3 - 2 * touch) * 4.5;
      } else {
        if (touch) {
          const push = touch * 5200;
          fx += (dx / near) * push;
          fy += (dy / near) * push;
        }
        // two slow waves crossing the crowd
        const wave = Math.sin(hx * 0.011 + hy * 0.006 - clock * 1.5);
        const cross = Math.sin(hy * 0.012 - hx * 0.005 + clock * 1.1);
        x = cross * 4 * swell;
        y = wave * 4 * swell;
        r += (wave + cross) * 1.3 * swell;
      }
      d.vx = (d.vx + fx * dt) * Math.exp(-11 * dt);
      d.vy = (d.vy + fy * dt) * Math.exp(-11 * dt);
      d.x += d.vx * dt;
      d.y += d.vy * dt;
      d.pop *= Math.exp(-5 * dt);
      r += d.pop * 12;
      x += d.x;
      y += d.y;
      ctx.moveTo(x + r, y);
      ctx.arc(x, y, r, 0, 7);
    }
    ctx.fill();

    ctx.fillStyle = ink;
    gone = gone.filter((g) => (g.life -= dt * 1.3) > 0);
    for (const g of gone) {
      g.vy += g.fall * dt;
      g.x += g.vx * dt;
      g.y += g.vy * dt;
      ctx.globalAlpha = g.life;
      ctx.beginPath();
      ctx.arc(g.x, g.y, 7.5, 0, 7);
      ctx.fill();
    }
    ctx.globalAlpha = 1;
  }

  new ResizeObserver(() => {
    const px = Math.round(canvas.clientWidth * Math.min(devicePixelRatio, 2));
    canvas.width = canvas.height = px;
    scale = px / (1000 + 2 * BLEED);
  }).observe(canvas);

  // no work while the pool is off screen
  new IntersectionObserver(([e]) => {
    cancelAnimationFrame(frame);
    last = performance.now();
    if (e.isIntersecting) frame = requestAnimationFrame(tick);
  }).observe(canvas);

  const away = () => (pointer.on = false);
  addEventListener("pointermove", (e) => {
    const box = canvas.getBoundingClientRect();
    const unit = (1000 + 2 * BLEED) / box.width;
    pointer.x = (e.clientX - box.left) * unit - BLEED;
    pointer.y = (e.clientY - box.top) * unit - BLEED;
    pointer.on = Math.hypot(pointer.x - 500, pointer.y - 500) < 500 + REACH;
  });
  document.documentElement.addEventListener("pointerleave", away);
  addEventListener("pointerup", (e) => e.pointerType !== "mouse" && away());
  addEventListener("pointercancel", away);

  /** Move to a new pool. Dots that leave fly outward, or drop if the pool was slashed. */
  return (next: { total: number; mine: number }, slashed: boolean) => {
    while (live.length > next.total) {
      const d = live.pop()!;
      const [dx, dy] = [d.x - 500, d.y - 500];
      const far = Math.hypot(dx, dy) || 1;
      const speed = 60 + Math.random() * 120;
      gone.push(
        slashed
          ? { x: d.x, y: d.y, vx: (Math.random() - 0.5) * 120, vy: -60 * Math.random(), fall: 1500, life: 1 }
          : { x: d.x, y: d.y, vx: (dx / far) * speed, vy: (dy / far) * speed, fall: 0, life: 1 },
      );
    }
    while (live.length < next.total) {
      const d = at(live.length, next.total);
      const out = 1.25 + Math.random() * 0.15;
      d.x = 500 + (d.x - 500) * out;
      d.y = 500 + (d.y - 500) * out;
      d.wait = Math.random() * 0.35;
      live.push(d);
    }
    for (let i = mine; i < next.mine; i++) live[i].pop = 1;
    mine = next.mine;
  };
}
