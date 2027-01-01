// The proof as one file to download and check: /alpenglow.lean
import file from "../Alpenglow.lean?raw";

export const GET = () => new Response(file, { headers: { "Content-Type": "text/plain; charset=utf-8" } });
