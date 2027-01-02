import Lake
open Lake DSL

package tau where
  leanOptions := #[⟨`warningAsError, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

/-- The τ development (flat module names, as in the original sources). -/
lean_lib Tau where
  srcDir := "src"
  roots := #[`Attach,`Attain,`Bank,`Bootstrap,`Bridge,`Cases,`Central,`Choice,`Classify,`Closure,`Complete,`DAG,`Decode,`Eight,`Equality,`EvenLower,`Exchange,`Extremal,`Fallback,`Families,`Finish,`First,`Five,`Flat,`Formula,`Full,`Game,`Gap,`Glue,`Growth,`GrowthB,`Guard,`History,`Join8,`Laws,`Layout,`Local,`Lower12,`Maximum,`Minimal,`Narrow,`Network,`Odd,`Output,`Pad,`Pair,`Parity,`Polynomial,`Prefix,`Profiles,`Profiles15,`Proof,`Prune,`Rank,`Raw,`Real,`Resolution,`Resource,`Results,`Scale,`Second,`Seed,`Sequence,`Seven,`SevenCert,`SevenCore,`SevenOnly,`Six,`Slots,`Spread,`Square,`Strict,`Summary15,`Tape,`Transfer,`Triangle,`Two,`TwoDAG,`Uniform,`Update,`UpperDAG]

/-- Depth-two (monotone DNF) exact formula. -/
lean_lib Dnf where
  srcDir := "src"
  roots := #[`DnfFormula]
