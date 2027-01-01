import { defineConfig } from "astro/config";

// CSS and JS go inside the page. As separate files they get a new name on every deploy,
// and anyone still holding the old page for a moment would find them gone.
export default defineConfig({
  build: { inlineStylesheets: "always" },
  vite: { build: { assetsInlineLimit: (file) => !file.endsWith(".woff2") } },
});
