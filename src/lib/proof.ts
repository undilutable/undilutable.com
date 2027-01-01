// Undilutable.lean is a copy of the file in stake-pool-lean. Copy it again whenever the proof changes.
import file from "../Undilutable.lean?raw";

export const repo = "https://github.com/undilutable/stake-pool-lean";

/** The statement of `undilutable`, without its proof. */
export const theorem = file.match(/^theorem undilutable [\s\S]*?(?= := by)/m)![0];

/** The whole file, cut at its `/-! ## Heading -/` comments. */
export const sections = file.split(/^(?=\/-! ## )/m).map((code) => ({
  heading: code.match(/^\/-! ## (.*?)(?: -\/)?$/m)?.[1] ?? "",
  code: code.trimEnd(),
}));
