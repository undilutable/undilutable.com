// Each proof as one file to download and check, e.g. /alpenglow.lean
import alpenglow from "../Alpenglow.lean?raw";
import liquidityPool from "../LiquidityPool.lean?raw";
import singlePool from "../SinglePool.lean?raw";

const files: Record<string, string> = { alpenglow, "liquidity-pool": liquidityPool, "single-pool": singlePool };

export const getStaticPaths = () => Object.keys(files).map((proof) => ({ params: { proof } }));
export const GET = ({ params }: { params: { proof: string } }) =>
  new Response(files[params.proof], { headers: { "Content-Type": "text/plain; charset=utf-8" } });
