# Provenance

Lean sources in `src/` were copied unchanged from the private development repository, except the six `packing/majorization` files, which were converted to the module system exactly as in the original build script (`module` header, `public import`, `@[expose] public section` in place of `set_option autoImplicit false`).

* Codex development: branch `codex/tsugi-4-evolve-20261231`, commit `861e8c3d3a63ff33af08b1af022c4af06ece9d71`, directory `proposals/tsugi-recursive-20261228/evolve4/tsugi5-bridge/v8/` (and `.../packing/majorization/`).
* `DnfFormula.lean`: branch `claude/tsugi-swarm-20261231`, directory `proposals/tsugi-recursive-20261228/swarm/dnf-formula/`.

| file | source | sha256 |
|---|---|---|
| `Attach.lean` | `evolve4/tsugi5-bridge/v8/round8/Attach.lean` | `6bbb971d5aa5e53a…` |
| `Attain.lean` | `evolve4/tsugi5-bridge/v8/round9/Attain.lean` | `eadd74cf9dd40c32…` |
| `Bank.lean` | `evolve4/tsugi5-bridge/v8/round10/Bank.lean` | `f810a3d2fbd3a35b…` |
| `Bootstrap.lean` | `evolve4/tsugi5-bridge/v8/round11/Bootstrap.lean` | `406ee78b67aaf30b…` |
| `Bridge.lean` | `evolve4/tsugi5-bridge/v8/round10/Bridge.lean` | `f13b15a9aa75ad18…` |
| `Cases.lean` | `evolve4/tsugi5-bridge/v8/round10/Cases.lean` | `b4faa63cf97a21b9…` |
| `Central.lean` | `evolve4/tsugi5-bridge/v8/round12/bounds/Central.lean` | `61c46330d8842adc…` |
| `Choice.lean` | `evolve4/packing/majorization/Choice.lean (module-system conversion)` | `c343eee663a5d452…` |
| `Classify.lean` | `evolve4/tsugi5-bridge/v8/round11/Classify.lean` | `35ba65d9572e2e09…` |
| `Closure.lean` | `evolve4/tsugi5-bridge/v8/round9/Closure.lean` | `5d6bec90424056b1…` |
| `Complete.lean` | `evolve4/tsugi5-bridge/v8/round10/Complete.lean` | `102d7fdf6064d449…` |
| `DAG.lean` | `evolve4/tsugi5-bridge/v8/round7/dag/DAG.lean` | `248b8b8186190ca2…` |
| `Decode.lean` | `evolve4/tsugi5-bridge/v8/round10/Decode.lean` | `e9480b61008249c1…` |
| `DnfFormula.lean` | `swarm/dnf-formula/DnfFormula.lean` | `a5acd2439aa1e454…` |
| `Eight.lean` | `evolve4/tsugi5-bridge/v8/round13/eight/Eight.lean` | `f064b7be8d1761c4…` |
| `Equality.lean` | `evolve4/tsugi5-bridge/v8/round8/Equality.lean` | `24a0ad326ff090c0…` |
| `EvenLower.lean` | `evolve4/tsugi5-bridge/v8/round11/EvenLower.lean` | `0923bd1fc7cd95de…` |
| `Exchange.lean` | `evolve4/tsugi5-bridge/v8/round8/Exchange.lean` | `19de1ab96e3c1f2e…` |
| `Extremal.lean` | `evolve4/tsugi5-bridge/v8/round9/Extremal.lean` | `b4d42a159f20d3e5…` |
| `Fallback.lean` | `evolve4/tsugi5-bridge/v8/round6/Fallback.lean` | `9862c09f6881c7f9…` |
| `Families.lean` | `evolve4/tsugi5-bridge/v8/round12/Families.lean` | `6a2a366497b1b351…` |
| `Finish.lean` | `evolve4/tsugi5-bridge/v8/round13/eight/Finish.lean` | `cca93513c6409db9…` |
| `First.lean` | `evolve4/tsugi5-bridge/v8/round10/First.lean` | `6456ceef17509638…` |
| `Five.lean` | `evolve4/tsugi5-bridge/v8/round12/bounds/Five.lean` | `c156012b75371fb5…` |
| `Flat.lean` | `evolve4/tsugi5-bridge/v8/round8/Flat.lean` | `69e413f1f040a6f8…` |
| `Formula.lean` | `evolve4/tsugi5-bridge/v8/round9/Formula.lean` | `29c5ddc8e3dc3cee…` |
| `Full.lean` | `evolve4/tsugi5-bridge/v8/round7/Full.lean` | `6116604fbec9bca5…` |
| `Game.lean` | `evolve4/tsugi5-bridge/v8/round10/Game.lean` | `368144d8fcea4b12…` |
| `Gap.lean` | `evolve4/tsugi5-bridge/v8/round12/Gap.lean` | `c3580f856730fa08…` |
| `Glue.lean` | `evolve4/tsugi5-bridge/v8/round7/Glue.lean` | `5db172fab2b2b14d…` |
| `Growth.lean` | `evolve4/packing/majorization/Growth.lean (module-system conversion)` | `8e1681c614bef75e…` |
| `GrowthB.lean` | `evolve4/tsugi5-bridge/v8/round13/GrowthB.lean` | `1a61ede561d5e5a8…` |
| `Guard.lean` | `evolve4/tsugi5-bridge/v8/round10/Guard.lean` | `07214fa21f118145…` |
| `History.lean` | `evolve4/tsugi5-bridge/v8/round7/History.lean` | `f56c4d1bc27cd535…` |
| `Join8.lean` | `evolve4/tsugi5-bridge/v8/round13/eight/Join8.lean` | `e2823af22d0c39b4…` |
| `Laws.lean` | `evolve4/tsugi5-bridge/v8/round11/Laws.lean` | `0763ef77184fa769…` |
| `Layout.lean` | `evolve4/tsugi5-bridge/v8/round10/Layout.lean` | `29aad3ec67091138…` |
| `Local.lean` | `evolve4/tsugi5-bridge/v8/round6/tree/Local.lean` | `7454a994496a7c7a…` |
| `Lower12.lean` | `evolve4/tsugi5-bridge/v8/round12/Lower12.lean` | `efb14c769396a640…` |
| `Maximum.lean` | `evolve4/tsugi5-bridge/v8/round9/Maximum.lean` | `681c2f83b0647ac1…` |
| `Minimal.lean` | `evolve4/tsugi5-bridge/v8/round13/Minimal.lean` | `67d66b338d3e9ddb…` |
| `Narrow.lean` | `evolve4/tsugi5-bridge/v8/round13/Narrow.lean` | `ca4f09d0c219de9c…` |
| `Network.lean` | `evolve4/tsugi5-bridge/v8/round6/Network.lean` | `252e2dedaa5f7c91…` |
| `Odd.lean` | `evolve4/tsugi5-bridge/v8/round10/Odd.lean` | `997e97a86c0af223…` |
| `Output.lean` | `evolve4/packing/majorization/Output.lean (module-system conversion)` | `926e609084f3c903…` |
| `Pad.lean` | `evolve4/tsugi5-bridge/v8/round10/Pad.lean` | `566f6a5bef25af2b…` |
| `Pair.lean` | `evolve4/tsugi5-bridge/v8/round10/Pair.lean` | `f51cbe5f513fff63…` |
| `Parity.lean` | `evolve4/tsugi5-bridge/v8/round13/Parity.lean` | `b46a0ddce303bf86…` |
| `Polynomial.lean` | `evolve4/tsugi5-bridge/v8/round12/Polynomial.lean` | `30076e664fd90611…` |
| `Prefix.lean` | `evolve4/tsugi5-bridge/v8/round11/Prefix.lean` | `cf50e881ff1bafea…` |
| `Profiles.lean` | `evolve4/tsugi5-bridge/v8/round9/Profiles.lean` | `9246a6acf0ee7a78…` |
| `Profiles15.lean` | `evolve4/tsugi5-bridge/v8/round11/Profiles15.lean` | `5de887f4a7a4f039…` |
| `Proof.lean` | `evolve4/tsugi5-bridge/v8/round13/Proof.lean` | `92cc7b492ed1d31a…` |
| `Prune.lean` | `evolve4/tsugi5-bridge/v8/round10/Prune.lean` | `e98458819eb29dc4…` |
| `Rank.lean` | `evolve4/tsugi5-bridge/v8/round5/lean/Rank.lean` | `91cea2862dc6ff58…` |
| `Raw.lean` | `evolve4/tsugi5-bridge/v8/round10/Raw.lean` | `43e4b36fd9f7974d…` |
| `Real.lean` | `evolve4/tsugi5-bridge/v8/round9/Real.lean` | `486bfbac917725ba…` |
| `Resolution.lean` | `evolve4/tsugi5-bridge/v8/round12/bounds/Resolution.lean` | `3aeb1e26e845a8a7…` |
| `Resource.lean` | `evolve4/tsugi5-bridge/v8/round10/Resource.lean` | `447b4f353c54d5bb…` |
| `Results.lean` | `evolve4/tsugi5-bridge/v8/round10/Results.lean` | `a7975adcac25bd45…` |
| `Scale.lean` | `evolve4/tsugi5-bridge/v8/round7/Scale.lean` | `cddf5afeccf2c8b9…` |
| `Second.lean` | `evolve4/tsugi5-bridge/v8/round10/Second.lean` | `8f71201f89ae4fa3…` |
| `Seed.lean` | `evolve4/tsugi5-bridge/v8/round9/Seed.lean` | `7ebdd353c7923b00…` |
| `Sequence.lean` | `evolve4/packing/majorization/Sequence.lean (module-system conversion)` | `ac94b24897dda496…` |
| `Seven.lean` | `evolve4/tsugi5-bridge/v8/round13/seven/Seven.lean` | `1bc4b5fbabad0849…` |
| `SevenCert.lean` | `evolve4/tsugi5-bridge/v8/round13/seven/SevenCert.lean` | `b9087af3cbb1b7e7…` |
| `SevenCore.lean` | `evolve4/tsugi5-bridge/v8/round13/seven/SevenCore.lean` | `df5f1521275dcac0…` |
| `SevenOnly.lean` | `evolve4/tsugi5-bridge/v8/round13/seven/SevenOnly.lean` | `ce360d21c3dce4a5…` |
| `Six.lean` | `evolve4/tsugi5-bridge/v8/round13/Six.lean` | `2d201b754971fc63…` |
| `Slots.lean` | `evolve4/tsugi5-bridge/v8/round9/two/Slots.lean` | `573b0b9939abb7dc…` |
| `Spread.lean` | `evolve4/tsugi5-bridge/v8/round13/Spread.lean` | `dd913cdcd715e0b2…` |
| `Square.lean` | `evolve4/packing/majorization/Square.lean (module-system conversion)` | `5ad036eae497313d…` |
| `Strict.lean` | `evolve4/tsugi5-bridge/v8/round8/Strict.lean` | `1bd5586a4efc6ecd…` |
| `Summary15.lean` | `evolve4/tsugi5-bridge/v8/round11/Summary15.lean` | `f09ffd7dc7bd725f…` |
| `Tape.lean` | `evolve4/tsugi5-bridge/v8/round10/Tape.lean` | `3f92d81ca541abc7…` |
| `Transfer.lean` | `evolve4/tsugi5-bridge/v8/round10/Transfer.lean` | `4ceda1f1bbf2629f…` |
| `Triangle.lean` | `evolve4/tsugi5-bridge/v8/round10/Triangle.lean` | `df2edee9e2084dff…` |
| `Two.lean` | `evolve4/tsugi5-bridge/v8/round9/two/Two.lean` | `a253fa8e33ce357f…` |
| `TwoDAG.lean` | `evolve4/tsugi5-bridge/v8/round9/two/TwoDAG.lean` | `e9a21b3e59a5107c…` |
| `Uniform.lean` | `evolve4/tsugi5-bridge/v8/round12/Uniform.lean` | `8312cebe6ac07327…` |
| `Update.lean` | `evolve4/packing/majorization/Update.lean (module-system conversion)` | `3c8d21257f3a4542…` |
| `UpperDAG.lean` | `evolve4/tsugi5-bridge/v8/round9/UpperDAG.lean` | `df84b2f9d90910d3…` |
