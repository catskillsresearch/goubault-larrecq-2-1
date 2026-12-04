# Proof holes (Goubault-Larrecq Problem 2.1 / GoubaultLarrecq21)

File-level inventory of Lean modules. A module is **done** only if it is listed in `VERIFIED` in `scripts/build_holes.py`, all hard import-deps are done, **and** the file contains no `sorry`. A subgoal is **done** exactly when `sorryAx` is not among its `#print axioms` (recorded by `scripts/axioms_check.py` in `holes-axioms.json`); it is **open** if its own body has `sorry`, and **blocked** if it uses `sorry` only through lemmas it cites.

**Updated:** 2026-12-04T14:05:22Z  
**`sorry` occurrences:** 168 · 1 open · 179 blocked · 0 done + 16 provisional (goals + subgoals) · goals {'open': 1, 'blocked': 55, 'provisional': 4, 'done': 0} · subgoals {'open': 0, 'blocked': 124, 'provisional': 12, 'done': 0} · 55 file(s) with `sorry`.

**Live board:** [`holes.html`](holes.html) (graph embedded; open the file directly).

```bash
python3 scripts/axioms_check.py  # after lake build: #print axioms per subgoal -> holes-axioms.json
python3 scripts/build_holes.py   # refreshes HOLES.md, holes-graph.json, holes-edges.txt, holes.html
scripts/serve_holes.sh           # http://127.0.0.1:8772/holes.html
```

## Paper goals

| Status | Module | Paper | `sorry` | Holes |
|---|---|---|---|---|
| blocked | `Main` | Main theorems (V, V_≤1, V_1) | 5 | `V_isFS`, `V_le_one_isFS`, `prob_retract_of_subprob`, `V_one_isFS_of_pointed`, `V_one_twoPoint_not_FS` |
| blocked | `IsFSDomain` | FS-domain | 3 | `implies_continuous`, `closed_under_retract`, `subdcpo_of_isLowerSet` |
| blocked | `ContValuation` | continuous valuation V | 5 | `instDcpoContValuation`, `instContinuousDcpoContValuation`, `smul`, `add`, `finsetSum_exists` |
| blocked | `approxOp` | approximating operator Q (Component 5) | 13 | `approxOp`, `mono`, `apply`, `le_anchorBound`, `le_capacity`, `ge_sum_rawTerm`, `ge_on_plateau`, `mono_simple`, `mono_atom_add`, `mono_upward_move`, `mono_of_simple_wayBelow`, `tendsto_along_directed`, `eq_ofReal_of_finite` |

## Open now

| Module | Paper | `sorry` | Holes |
|---|---|---|---|
| `Dcpo` | dcpo (unpointed) | 0 | (review → VERIFIED) |

## Subgoals (helper lemmas/defs)

Each helper a goal depends on is its own board node `Module::Name`. Label it by opening its docstring with `**Subgoal** (<paper item>)`.

| Status | Subgoal | Label | `sorry` |
|---|---|---|---|
| blocked | `Component1::batch_reaching_list` | subgoal of Component 1: square saturation (untagged) | 1 |
| provisional | `Component1::component1_square_saturation` | subgoal of Component 1: square saturation (untagged) | 0 |
| blocked | `Component2::cell_dom_aux` | subgoal of Component 2: profiles (untagged) | 1 |
| blocked | `Component2::upper_dom_aux` | subgoal of Component 2: profiles (untagged) | 1 |
| blocked | `Component2::upper_union_A_subset_of_anchors_mem` | subgoal of Component 2: profiles (untagged) | 1 |
| blocked | `Component3::ScottOpen.upper_preimage` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component3::component3_anchor_dom` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component3::component3_pushforward_sum` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component3::component3_telescoping` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component3::ennreal_eq_add_tsub_of_add_eq` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component3::finset_exists_minimal_subset` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component3::upper_erase_minimal_props` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component5::active_upperClosure_props` | subgoal of Component 5: capacity & separation (untagged) | 1 |
| blocked | `Component5::component5_capacity_and_separation` | subgoal of Component 5: capacity & separation (untagged) | 1 |
| blocked | `Component5::component5_finite_separation` | subgoal of Component 5: capacity & separation (untagged) | 1 |
| blocked | `Component5::roundGrid_spec` | subgoal of Component 5: capacity & separation (untagged) | 1 |
| blocked | `Component6::atom_add_updates` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::cell_self_taper_le` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::component6_elementary_transport` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::component6_scott_continuous` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::directed_subtype_atTop_neBot` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::eval_tendsto_of_dSup` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::splitting_lemma_simple` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::upward_move_updates_eq` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::upward_move_updates_ssubset` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component7::TentParams.choose` | subgoal of Component 7: batch reaching (untagged) | 1 |
| blocked | `Component7::component7_batch_reaching` | subgoal of Component 7: batch reaching (untagged) | 1 |
| blocked | `Component7::fin_batch_fs_pushforward_reach` | subgoal of Component 7: batch reaching (untagged) | 1 |
| blocked | `Component7::finset_pos_min_and_max` | subgoal of Component 7: batch reaching (untagged) | 1 |
| blocked | `Component7::single_fs_pushforward_reach` | subgoal of Component 7: batch reaching (untagged) | 1 |
| provisional | `ContValuation::ContValuation.congr_carrier` | subgoal of continuous valuation V (untagged) | 0 |
| provisional | `ContValuation::ContValuation.finsetSum_apply` | subgoal of continuous valuation V (untagged) | 0 |
| blocked | `ContValuation::ContValuation.finsetSum_exists` | subgoal of continuous valuation V (untagged) | 1 |
| blocked | `ContinuousDcpo::WayBelow.interpolation` | subgoal of continuous dcpo (untagged) | 1 |
| blocked | `DirectedHelpers::directedOn_finset_ub` | subgoal of DirectedHelpers (untagged) | 1 |
| blocked | `DirectedHelpers::directed_finset_cover_cofinal` | subgoal of DirectedHelpers (untagged) | 1 |
| blocked | `FPlus::FPlus.bound` | subgoal of FPlus (untagged) | 1 |
| blocked | `FPlus::FPlus.continuous` | subgoal of FPlus (untagged) | 1 |
| blocked | `FPlus::FPlus.cross_transport_comp` | subgoal of FPlus (untagged) | 1 |
| blocked | `FPlus::FPlus.mono` | subgoal of FPlus (untagged) | 1 |
| blocked | `FPlusReal::FPlusReal.continuous` | subgoal of FPlusReal (untagged) | 1 |
| blocked | `IsFSDomain::IsFSDomain.closed_under_retract` | subgoal of FS-domain (untagged) | 1 |
| blocked | `IsFSDomain::IsFSDomain.subdcpo_of_isLowerSet` | subgoal of FS-domain (untagged) | 1 |
| provisional | `IsFinitelySeparated::IsFinitelySeparated.comp_self` | subgoal of finitely separated map (untagged) | 0 |
| provisional | `IsFinitelySeparated::IsFinitelySeparated.le_id` | subgoal of finitely separated map (untagged) | 0 |
| provisional | `IsFinitelySeparated::IsFinitelySeparated.wayBelow` | subgoal of finitely separated map (untagged) | 0 |
| blocked | `IsSimpleValuation::IsSimpleValuation.basis_interpolation` | subgoal of simple valuations (untagged) | 1 |
| blocked | `IsSimpleValuation::IsSimpleValuation.total_lt_top` | subgoal of simple valuations (untagged) | 1 |
| blocked | `IsSimpleValuation::IsSimpleValuation.wayBelow_basis` | subgoal of simple valuations (untagged) | 1 |
| blocked | `Main::V_isFS` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Main::V_le_one_isFS` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Main::V_one_isFS_of_pointed` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Main::V_one_twoPoint_not_FS` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Main::prob_retract_of_subprob` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Misc::mul_log_div_le_sub` | subgoal of Misc (untagged) | 1 |
| blocked | `ScottContinuous::ScottContinuous.comp` | subgoal of Scott continuity (untagged) | 1 |
| blocked | `ScottOpen::ScottOpen.compl_finset_Iic` | subgoal of Scott topology (untagged) | 1 |
| blocked | `ScottOpen::ScottOpen.inter_scott` | subgoal of Scott topology (untagged) | 1 |
| blocked | `ScottOpen::ScottOpen.preimage_scott` | subgoal of Scott topology (untagged) | 1 |
| blocked | `ScottOpen::ScottOpen.union_scott` | subgoal of Scott topology (untagged) | 1 |
| provisional | `SubprobSet::SubprobSet.isLowerSet` | subgoal of subprobability set (untagged) | 0 |
| blocked | `TentParams::TentParams.K0_lt_K` | subgoal of log-tent parameters (Component 4) (untagged) | 1 |
| provisional | `TentParams::TentParams.K0_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.K_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.a1_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.a_lt_K0` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| blocked | `TentParams::TentParams.a_lt_a1` | subgoal of log-tent parameters (Component 4) (untagged) | 1 |
| blocked | `WPlusReal::WPlusReal.continuous` | subgoal of WPlusReal (untagged) | 1 |
| blocked | `WayBelow::WayBelow.le` | subgoal of way-below ≪ (untagged) | 1 |
| blocked | `anchor::anchor.cell_dom` | subgoal of anchor (untagged) | 1 |
| blocked | `anchor::anchor.mem_scottOpen_imp_A_sub` | subgoal of anchor (untagged) | 1 |
| blocked | `anchor::anchor.not_mem_scottOpen_imp_C_disjoint` | subgoal of anchor (untagged) | 1 |
| blocked | `anchor::anchor.upper_dom` | subgoal of anchor (untagged) | 1 |
| blocked | `approxOp::approxOp.apply` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.eq_ofReal_of_finite` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.ge_on_plateau` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.ge_sum_rawTerm` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.le_anchorBound` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.le_capacity` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.mono` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.mono_atom_add` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.mono_of_simple_wayBelow` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.mono_simple` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.mono_upward_move` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.tendsto_along_directed` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `cellVal::cellVal.le_A` | subgoal of cellVal (untagged) | 1 |
| blocked | `cellVal::cellVal.univ` | subgoal of cellVal (untagged) | 1 |
| blocked | `clamp::clamp.continuous` | subgoal of clamp (untagged) | 1 |
| blocked | `clamp::clamp.ofReal_le` | subgoal of clamp (untagged) | 1 |
| blocked | `diffVal::diffVal.modular` | subgoal of diffVal (untagged) | 1 |
| blocked | `diffVal::diffVal.mono` | subgoal of diffVal (untagged) | 1 |
| blocked | `diffVal::diffVal.scott` | subgoal of diffVal (untagged) | 1 |
| blocked | `diffVal::diffVal.strict` | subgoal of diffVal (untagged) | 1 |
| blocked | `diffVal::diffVal.telescoping_inter` | subgoal of diffVal (untagged) | 1 |
| blocked | `dirac::dirac.apply` | subgoal of Dirac δ_x (untagged) | 1 |
| blocked | `dirac::dirac.is_valuation` | subgoal of Dirac δ_x (untagged) | 1 |
| blocked | `eta::eta.nonneg` | subgoal of eta (untagged) | 1 |
| blocked | `eta::eta.one_sub_pos` | subgoal of eta (untagged) | 1 |
| blocked | `eta::eta.one_sub_sq_pos` | subgoal of eta (untagged) | 1 |
| blocked | `eta::eta.pos_of_nonempty` | subgoal of eta (untagged) | 1 |
| blocked | `openA::openA.antitone` | subgoal of openA (untagged) | 1 |
| blocked | `openA::openA.preimage_insert_union` | subgoal of openA (untagged) | 1 |
| blocked | `openA::openA.preimage_inter_eq_B` | subgoal of openA (untagged) | 1 |
| blocked | `openA::openA.sdiff_B_eq_C` | subgoal of openA (untagged) | 1 |
| blocked | `openA::openA.subset_B_of_ssubset` | subgoal of openA (untagged) | 1 |
| blocked | `openB::openB.subset_A` | subgoal of openB (untagged) | 1 |
| blocked | `profile::profile.attains_dSup` | subgoal of profile (untagged) | 1 |
| blocked | `profile::profile.exists_mem_of_dSup` | subgoal of profile (untagged) | 1 |
| blocked | `profile::profile.mem_iff` | subgoal of profile (untagged) | 1 |
| blocked | `profile::profile.mono` | subgoal of profile (untagged) | 1 |
| blocked | `profile::profile.not_mem_iff` | subgoal of profile (untagged) | 1 |
| blocked | `profile::profile.subset_sep` | subgoal of profile (untagged) | 1 |
| blocked | `profileRange::profileRange.mem_iff` | subgoal of profileRange (untagged) | 1 |
| blocked | `profileRep::profileRep.spec` | subgoal of profileRep (untagged) | 1 |
| blocked | `psiBuf::TentParams.zero_le_a_vanishes` | subgoal of psiBuf (untagged) | 1 |
| blocked | `psiBuf::psiBuf.bound` | subgoal of psiBuf (untagged) | 1 |
| blocked | `psiBuf::psiBuf.continuous` | subgoal of psiBuf (untagged) | 1 |
| blocked | `psiBuf::psiBuf.mono` | subgoal of psiBuf (untagged) | 1 |
| blocked | `psiBuf::psiBuf.self_taper_comp` | subgoal of psiBuf (untagged) | 1 |
| blocked | `psiReal::psiReal.continuous` | subgoal of psiReal (untagged) | 1 |
| blocked | `pushforward::pushforward.scott` | subgoal of pushforward g_*μ (untagged) | 1 |
| blocked | `sqFamily::sqFamily.directed` | subgoal of square family {h²} (untagged) | 1 |
| blocked | `sqFamily::sqFamily.dominated_pair` | subgoal of square family {h²} (untagged) | 1 |
| blocked | `sqFamily::sqFamily.fs` | subgoal of square family {h²} (untagged) | 1 |
| blocked | `sqFamily::sqFamily.isLUB` | subgoal of square family {h²} (untagged) | 1 |
| provisional | `sqFamily::sqFamily.nonempty` | subgoal of square family {h²} (untagged) | 0 |
| blocked | `wPlus::wPlus.continuous` | subgoal of wPlus (untagged) | 1 |
| blocked | `wPlus::wPlus.eq_one_on_plateau` | subgoal of wPlus (untagged) | 1 |
| blocked | `wPlus::wPlus.le_one` | subgoal of wPlus (untagged) | 1 |
| blocked | `wPlus::wPlus.nonneg` | subgoal of wPlus (untagged) | 1 |
| blocked | `wPlusReal::wPlusReal.continuous` | subgoal of wPlusReal (untagged) | 1 |
| blocked | `wTent::wTent.continuous` | subgoal of wTent (untagged) | 1 |
| blocked | `wTent::wTent.eq_one_on_plateau` | subgoal of wTent (untagged) | 1 |
| blocked | `wTent::wTent.le_one` | subgoal of wTent (untagged) | 1 |
| blocked | `wTent::wTent.nonneg` | subgoal of wTent (untagged) | 1 |
| blocked | `wTentReal::wTentReal.continuous` | subgoal of wTentReal (untagged) | 1 |

## All modules by section

### Domain theory core

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `ContinuousDcpo` | continuous dcpo | 1 | `ContinuousDcpo::WayBelow.interpolation`, `Dcpo`, `DirectedHelpers`, `ScottContinuous`, `WayBelow` |
| open | `Dcpo` | dcpo (unpointed) | 0 |  |
| blocked | `DirectedHelpers` |  | 2 | `Dcpo`, `DirectedHelpers::directedOn_finset_ub`, `DirectedHelpers::directed_finset_cover_cofinal` |
| blocked | `IsFSDomain` | FS-domain | 3 | `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain::IsFSDomain.closed_under_retract`, `IsFSDomain::IsFSDomain.subdcpo_of_isLowerSet`, `IsFinitelySeparated`, `ScottContinuous`, `WayBelow` |
| provisional | `IsFinitelySeparated` | finitely separated map | 0 | `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFinitelySeparated::IsFinitelySeparated.comp_self`, `IsFinitelySeparated::IsFinitelySeparated.le_id`, `IsFinitelySeparated::IsFinitelySeparated.wayBelow`, `ScottContinuous`, `WayBelow` |
| blocked | `ScottContinuous` | Scott continuity | 1 | `Dcpo`, `DirectedHelpers`, `ScottContinuous::ScottContinuous.comp` |
| blocked | `ScottOpen` | Scott topology | 4 | `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `ScottContinuous`, `ScottOpen::ScottOpen.compl_finset_Iic`, `ScottOpen::ScottOpen.inter_scott`, `ScottOpen::ScottOpen.preimage_scott`, `ScottOpen::ScottOpen.union_scott`, `WayBelow` |
| blocked | `WayBelow` | way-below ≪ | 1 | `Dcpo`, `DirectedHelpers`, `ScottContinuous`, `WayBelow::WayBelow.le` |

### Continuous valuations

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `ContValuation` | continuous valuation V | 5 | `ContValuation::ContValuation.congr_carrier`, `ContValuation::ContValuation.finsetSum_apply`, `ContValuation::ContValuation.finsetSum_exists`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `ScottContinuous`, `ScottOpen`, `WayBelow`, `WayBelow::WayBelow.le` |
| blocked | `IsSimpleValuation` | simple valuations | 3 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation::IsSimpleValuation.basis_interpolation`, `IsSimpleValuation::IsSimpleValuation.total_lt_top`, `IsSimpleValuation::IsSimpleValuation.wayBelow_basis`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `dirac` |
| blocked | `ProbValuation` | V_1 | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow` |
| provisional | `SubprobSet` | subprobability set | 0 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `ScottContinuous`, `ScottOpen`, `SubprobSet::SubprobSet.isLowerSet`, `WayBelow` |
| blocked | `SubprobValuation` | V_≤1 | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `WayBelow` |
| blocked | `cellVal` |  | 3 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `anchor`, `cellC`, `cellVal::cellVal.le_A`, `cellVal::cellVal.univ`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `pushforward` |
| blocked | `diffVal` |  | 6 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `diffVal::diffVal.modular`, `diffVal::diffVal.mono`, `diffVal::diffVal.scott`, `diffVal::diffVal.strict`, `diffVal::diffVal.telescoping_inter`, `dirac`, `pushforward` |
| blocked | `dirac` | Dirac δ_x | 3 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `ScottContinuous`, `ScottOpen`, `WayBelow`, `dirac::dirac.apply`, `dirac::dirac.is_valuation` |
| blocked | `pushforward` | pushforward g_*μ | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `dirac`, `pushforward::pushforward.scott` |

### Profile–anchor decomposition

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| provisional | `ProfileData` | profile–anchor data (Component 2) | 0 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `anchor`, `anchor::anchor.cell_dom`, `anchor::anchor.upper_dom`, `cellC`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `pushforward` |
| blocked | `anchor` |  | 5 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `anchor::anchor.cell_dom`, `anchor::anchor.mem_scottOpen_imp_A_sub`, `anchor::anchor.not_mem_scottOpen_imp_C_disjoint`, `anchor::anchor.upper_dom`, `cellC`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `pushforward` |
| provisional | `cellC` |  | 0 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `pushforward` |
| blocked | `openA` |  | 6 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `diffVal`, `dirac`, `openA::openA.antitone`, `openA::openA.preimage_insert_union`, `openA::openA.preimage_inter_eq_B`, `openA::openA.sdiff_B_eq_C`, `openA::openA.subset_B_of_ssubset`, `preimageUpperScottOpen`, `profile`, `profileRange`, `pushforward` |
| blocked | `openB` |  | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `diffVal`, `dirac`, `openA`, `openB::openB.subset_A`, `preimageUpperScottOpen`, `profile`, `profileRange`, `pushforward` |
| blocked | `preimageUpperScottOpen` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `diffVal`, `dirac`, `profile`, `profileRange`, `pushforward` |
| blocked | `profile` |  | 7 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `diffVal`, `dirac`, `profile::profile.attains_dSup`, `profile::profile.exists_mem_of_dSup`, `profile::profile.mem_iff`, `profile::profile.mono`, `profile::profile.not_mem_iff`, `profile::profile.subset_sep`, `pushforward` |
| blocked | `profileRange` |  | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `diffVal`, `dirac`, `profile`, `profileRange::profileRange.mem_iff`, `pushforward` |
| blocked | `profileRep` |  | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `WayBelow`, `cellC`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep::profileRep.spec`, `pushforward` |

### Logarithmic tent & buffers

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `FPlus` |  | 5 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus::FPlus.bound`, `FPlus::FPlus.continuous`, `FPlus::FPlus.cross_transport_comp`, `FPlus::FPlus.mono`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiReal`, `pushforward`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `FPlusReal` |  | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlusReal::FPlusReal.continuous`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `pushforward`, `wPlusReal`, `wTentReal` |
| blocked | `TentParams` | log-tent parameters (Component 4) | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams::TentParams.K0_lt_K`, `TentParams::TentParams.K0_pos`, `TentParams::TentParams.K_pos`, `TentParams::TentParams.a1_pos`, `TentParams::TentParams.a_lt_K0`, `TentParams::TentParams.a_lt_a1`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `pushforward` |
| blocked | `WPlusReal` |  | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal::WPlusReal.continuous`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `pushforward`, `wPlusReal`, `wTentReal` |
| blocked | `clamp` |  | 3 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp::clamp.continuous`, `clamp::clamp.ofReal_le`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `pushforward` |
| blocked | `psiBuf` |  | 6 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf::TentParams.zero_le_a_vanishes`, `psiBuf::psiBuf.bound`, `psiBuf::psiBuf.continuous`, `psiBuf::psiBuf.mono`, `psiBuf::psiBuf.self_taper_comp`, `psiReal`, `pushforward`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `psiReal` |  | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiReal::psiReal.continuous`, `pushforward`, `wPlusReal`, `wTentReal` |
| blocked | `wPlus` |  | 5 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiReal`, `pushforward`, `wPlus::wPlus.continuous`, `wPlus::wPlus.eq_one_on_plateau`, `wPlus::wPlus.le_one`, `wPlus::wPlus.nonneg`, `wPlusReal`, `wTentReal` |
| blocked | `wPlusReal` |  | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `pushforward`, `wPlusReal::wPlusReal.continuous` |
| blocked | `wTent` |  | 5 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiReal`, `pushforward`, `wPlus`, `wPlusReal`, `wTent::wTent.continuous`, `wTent::wTent.eq_one_on_plateau`, `wTent::wTent.le_one`, `wTent::wTent.nonneg`, `wTentReal` |
| blocked | `wTentReal` |  | 2 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `pushforward`, `wPlusReal`, `wTentReal::wTentReal.continuous` |

### Approximating operator Q

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `activeProfiles` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `anchorBound` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `anchorCoeff` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `approxOp` | approximating operator Q (Component 5) | 13 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `anchorCoeff`, `approxOp::approxOp.apply`, `approxOp::approxOp.eq_ofReal_of_finite`, `approxOp::approxOp.ge_on_plateau`, `approxOp::approxOp.ge_sum_rawTerm`, `approxOp::approxOp.le_anchorBound`, `approxOp::approxOp.le_capacity`, `approxOp::approxOp.mono`, `approxOp::approxOp.mono_atom_add`, `approxOp::approxOp.mono_of_simple_wayBelow`, `approxOp::approxOp.mono_simple`, `approxOp::approxOp.mono_upward_move`, `approxOp::approxOp.tendsto_along_directed`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `approxOpReal` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `cellPushReal` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `coeffMax` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `anchorCoeff`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `eta` |  | 5 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `eta::eta.nonneg`, `eta::eta.one_sub_pos`, `eta::eta.one_sub_sq_pos`, `eta::eta.pos_of_nonempty`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `gridMesh` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `gridVal` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `indReal` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `kappa` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `eta`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `rawCoeff` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `rawTerm` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `dirac`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `sqFamily` | square family {h²} | 4 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `sqFamily::sqFamily.directed`, `sqFamily::sqFamily.dominated_pair`, `sqFamily::sqFamily.fs`, `sqFamily::sqFamily.isLUB`, `sqFamily::sqFamily.nonempty`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

### Proof components 1–7

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `Component1` | Component 1: square saturation | 1 | `Component1::batch_reaching_list`, `Component1::component1_square_saturation`, `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `Misc`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component2` | Component 2: profiles | 4 | `Component1`, `Component2::cell_dom_aux`, `Component2::upper_dom_aux`, `Component2::upper_union_A_subset_of_anchors_mem`, `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `Misc`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component3` | Component 3: cell valuations | 7 | `Component1`, `Component2`, `Component3::ScottOpen.upper_preimage`, `Component3::component3_anchor_dom`, `Component3::component3_pushforward_sum`, `Component3::component3_telescoping`, `Component3::ennreal_eq_add_tsub_of_add_eq`, `Component3::finset_exists_minimal_subset`, `Component3::upper_erase_minimal_props`, `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `Misc`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component5` | Component 5: capacity & separation | 4 | `Component1`, `Component2`, `Component3`, `Component5::active_upperClosure_props`, `Component5::component5_capacity_and_separation`, `Component5::component5_finite_separation`, `Component5::roundGrid_spec`, `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `Misc`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component6` | Component 6: Scott continuity of Q | 9 | `Component1`, `Component2`, `Component3`, `Component5`, `Component6::atom_add_updates`, `Component6::cell_self_taper_le`, `Component6::component6_elementary_transport`, `Component6::component6_scott_continuous`, `Component6::directed_subtype_atTop_neBot`, `Component6::eval_tendsto_of_dSup`, `Component6::splitting_lemma_simple`, `Component6::upward_move_updates_eq`, `Component6::upward_move_updates_ssubset`, `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `Misc`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component7` | Component 7: batch reaching | 5 | `Component1`, `Component2`, `Component3`, `Component5`, `Component6`, `Component7::TentParams.choose`, `Component7::component7_batch_reaching`, `Component7::fin_batch_fs_pushforward_reach`, `Component7::finset_pos_min_and_max`, `Component7::single_fs_pushforward_reach`, `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `Misc`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

### Main theorems

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `Main` | Main theorems (V, V_≤1, V_1) | 5 | `Component1`, `Component2`, `Component3`, `Component5`, `Component6`, `Component7`, `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `Main::V_isFS`, `Main::V_le_one_isFS`, `Main::V_one_isFS_of_pointed`, `Main::V_one_twoPoint_not_FS`, `Main::prob_retract_of_subprob`, `Misc`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

### Auxiliary

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `Misc` |  | 1 | `ContValuation`, `ContinuousDcpo`, `Dcpo`, `DirectedHelpers`, `FPlus`, `FPlusReal`, `IsFSDomain`, `IsFinitelySeparated`, `IsSimpleValuation`, `Misc::mul_log_div_le_sub`, `ProbValuation`, `ProfileData`, `ScottContinuous`, `ScottOpen`, `SubprobSet`, `SubprobValuation`, `TentParams`, `WPlusReal`, `WayBelow`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `dirac`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `pushforward`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

