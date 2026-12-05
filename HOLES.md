# Proof holes (Goubault-Larrecq Problem 2.1 / GoubaultLarrecq21)

File-level inventory of Lean modules. A module is **done** only if it is listed in `VERIFIED` in `scripts/build_holes.py`, all hard import-deps are done, **and** the file contains no `sorry`. A subgoal is **done** exactly when `sorryAx` is not among its `#print axioms` (recorded by `scripts/axioms_check.py` in `holes-axioms.json`); it is **open** if its own body has `sorry`, and **blocked** if it uses `sorry` only through lemmas it cites.

**Updated:** 2026-12-05T04:30:03Z  
**`sorry` occurrences:** 142 · 1 open · 151 blocked · 111 done + 7 provisional (goals + subgoals) · goals {'open': 0, 'blocked': 45, 'provisional': 2, 'done': 15} · subgoals {'open': 1, 'blocked': 106, 'provisional': 5, 'done': 96} · 45 file(s) with `sorry`.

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
| done | `IsFSDomain` | FS-domain | 0 |  |
| done | `ContValuation` | continuous valuation V | 0 |  |
| blocked | `approxOp` | approximating operator Q (Component 5) | 13 | `approxOp`, `mono`, `apply`, `le_anchorBound`, `le_capacity`, `ge_sum_rawTerm`, `ge_on_plateau`, `mono_simple`, `mono_atom_add`, `mono_upward_move`, `mono_of_simple_wayBelow`, `tendsto_along_directed`, `eq_ofReal_of_finite` |

## Open now

_None._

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
| done | `ContValuation::ContValuation.congr_carrier` | subgoal of continuous valuation V (untagged) | 0 |
| done | `ContValuation::ContValuation.finsetSum_apply` | subgoal of continuous valuation V (untagged) | 0 |
| done | `ContValuation::ContValuation.finsetSum_exists` | subgoal of continuous valuation V (untagged) | 0 |
| done | `ContinuousDcpo::WayBelow.interpolation` | subgoal of continuous dcpo | 0 |
| done | `Dcpo::Dcpo.dSup_le` | subgoal of dcpo | 0 |
| done | `Dcpo::Dcpo.le_dSup` | subgoal of dcpo | 0 |
| done | `DirectedHelpers::directedOn_finset_ub` | subgoal of directed helpers | 0 |
| done | `DirectedHelpers::directed_finset_cover_cofinal` | subgoal of directed helpers | 0 |
| done | `Dissection::Dissection.crescent_subset_of_mem` | subgoal of Jones §5.1 | 0 |
| done | `Dissection::Dissection.exists_finsetApprox_gt_on_open` | subgoal of Jones Lemma 5.3 / Thm 5.2 | 0 |
| done | `Dissection::Dissection.exists_telescoping_openDiff_gt` | subgoal of Jones Lemma 5.3 | 0 |
| done | `Dissection::Dissection.mkTelescoping_mass` | subgoal of Jones §5.1 | 0 |
| done | `Dissection::Dissection.openDiff_empty` | subgoal of Jones Lemma 5.3 / Thm 5.2 | 0 |
| done | `Dissection::Dissection.openDiff_eq_iSup_finsetApprox` | subgoal of Jones Lemma 5.3 / §5.1 note | 0 |
| done | `Dissection::Dissection.openDiff_eq_sub_of_le` | subgoal of Jones §5.1 note | 0 |
| done | `Dissection::Dissection.openDiff_union_le_left` | subgoal of Jones §5.1 | 0 |
| done | `Dissection::Dissection.telescopingW_last_eq_finsetApprox` | subgoal of Jones Lemma 5.3 | 0 |
| done | `Dissection::Dissection.telescopingW_mono` | subgoal of Jones Lemma 5.3 | 0 |
| done | `Dissection::Dissection.telescopingW_succ` | subgoal of Jones Lemma 5.3 | 0 |
| done | `Dissection::Dissection.telescopingW_zero` | subgoal of Jones Lemma 5.3 | 0 |
| done | `Dissection::Dissection.telescoping_step_mass` | subgoal of Jones Lemma 5.3 / §5.1 note | 0 |
| done | `Dissection::Dissection.telescoping_sum_le` | subgoal of Jones §5.1 | 0 |
| done | `Dissection::Dissection.telescoping_sum_mass` | subgoal of Jones Lemma 5.3 / §5.1 note | 0 |
| done | `Dissection::Dissection.toValuation_apply` | subgoal of Jones §5.1 | 0 |
| done | `Dissection::Dissection.toValuation_le_empty` | subgoal of Jones §5.1 | 0 |
| done | `Dissection::Dissection.toValuation_le_of_mem` | subgoal of Jones §5.1 | 0 |
| done | `Dissection::Dissection.toValuation_le_openDiff_telescoping` | subgoal of Jones Lemma 5.3 crescent step | 0 |
| done | `Dissection::Dissection.toValuation_le_telescoping` | subgoal of Jones §5.1 | 0 |
| done | `Dissection::Dissection.union_eq_crescent_wayBelow` | subgoal of Jones Lemma 5.3 / errata | 0 |
| done | `Dissection::Dissection.wayBelow_subset_of_mem` | subgoal of Jones §5.1 | 0 |
| blocked | `FPlus::FPlus.bound` | subgoal of FPlus (untagged) | 1 |
| blocked | `FPlus::FPlus.continuous` | subgoal of FPlus (untagged) | 1 |
| blocked | `FPlus::FPlus.cross_transport_comp` | subgoal of FPlus (untagged) | 1 |
| blocked | `FPlus::FPlus.mono` | subgoal of FPlus (untagged) | 1 |
| blocked | `FPlusReal::FPlusReal.continuous` | subgoal of FPlusReal (untagged) | 1 |
| done | `IsFSDomain::IsFSDomain.closed_under_retract` | subgoal of FS-domain (untagged) | 0 |
| done | `IsFSDomain::IsFSDomain.dcpo_of_isLowerSet` | subgoal of FS-domain | 0 |
| done | `IsFSDomain::IsFSDomain.subdcpo_of_isLowerSet` | subgoal of FS-domain (untagged) | 0 |
| done | `IsFinitelySeparated::IsFinitelySeparated.comp_self` | subgoal of finitely separated map | 0 |
| done | `IsFinitelySeparated::IsFinitelySeparated.le_id` | subgoal of finitely separated map | 0 |
| done | `IsFinitelySeparated::IsFinitelySeparated.wayBelow` | subgoal of finitely separated map | 0 |
| open | `IsSimpleValuation::IsSimpleValuation.basis_interpolation` | subgoal of Jones / Jung–Tix | 1 |
| done | `IsSimpleValuation::IsSimpleValuation.continuousDcpo_of_wayBelow_basis` | subgoal of Jones Cor. 5.4 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_finite_open_or_top_point` | subgoal of Jones Thm 5.2, infinite-mass edge | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_lt_one_smul_ge` | subgoal of Jones Cor 5.4 / §4.4 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_mem_wayBelow_of_mem_open` | subgoal of Jones §2.1.3 / §5.1 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_simple_gt_on_open` | subgoal of Jones Lemma 5.3 / Thm 5.2 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_simple_le_gt_on_crescent` | subgoal of Jones Lemma 5.3 crescent step | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_simple_le_gt_on_finset` | subgoal of Jones Lemma 5.3 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_simple_le_gt_on_opens` | subgoal of Jones Lemma 5.3, errata note 5 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_simple_passing_tests` | subgoal of Jones Thm 5.2 / Lemma 5.3 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_simple_wayBelow_gt_on_open` | subgoal of Jones Lemma 5.3 / §4.4 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_simple_wayBelow_join` | subgoal of Jones Thm 5.2 / Lemma 5.3 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_simple_wayBelow_le` | subgoal of Jones §4.4 / Lemma 4.12 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.exists_wayBelow_top_of_telescopingW_top` | subgoal of Jones §5.1 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.finsetDirac_apply` | subgoal of Jones §5.1 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.finsetDirac_le_of_le_on_wayBelow_unions` | subgoal of Jones Lemma 4.8 / Thm 5.2 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.isSimple_add` | subgoal of Jones §5.1 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.isSimple_finsetDirac` | subgoal of Jones §5.1 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.isSimple_finsetSum` | subgoal of Jones §5.1 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.mu_finsetUnion_le_sum` | subgoal of Jones §5.1 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.smul_dirac_wayBelow_of_top` | subgoal of Jones §4.4 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.smul_diracs_wayBelow` | subgoal of Jones Lemma 4.12 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.toValuation_isSimple` | subgoal of Jones §5.1 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.total_lt_top` | subgoal of Jones / Jung–Tix | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.wayBelow_basis` | subgoal of Jones Thm 5.2 / Cor 5.4 | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.wayBelow_of_finite_strict_tests` | subgoal of Jones Lemma 4.8 / Thm 5.2 | 0 |
| blocked | `Main::V_isFS` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Main::V_le_one_isFS` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Main::V_one_isFS_of_pointed` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Main::V_one_twoPoint_not_FS` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Main::prob_retract_of_subprob` | subgoal of Main theorems (V, V_≤1, V_1) (untagged) | 1 |
| blocked | `Misc::mul_log_div_le_sub` | subgoal of Misc (untagged) | 1 |
| done | `ScottContinuous::ScottContinuous.comp` | subgoal of Scott continuity | 0 |
| done | `ScottOpen::ScottOpen.compl_finset_Iic` | subgoal of Scott topology | 0 |
| done | `ScottOpen::ScottOpen.eq_iUnion_wayBelow` | subgoal of Jones §2.1.3 | 0 |
| done | `ScottOpen::ScottOpen.finsetInter_carrier` | subgoal of Scott topology (untagged) | 0 |
| done | `ScottOpen::ScottOpen.finsetUnion_carrier` | subgoal of Scott topology (untagged) | 0 |
| done | `ScottOpen::ScottOpen.inter_scott` | subgoal of Scott topology | 0 |
| done | `ScottOpen::ScottOpen.preimage_scott` | subgoal of Scott topology | 0 |
| done | `ScottOpen::ScottOpen.union_scott` | subgoal of Scott topology | 0 |
| done | `ScottOpen::ScottOpen.wayBelow_mem` | subgoal of Scott topology (untagged) | 0 |
| done | `SubprobSet::SubprobSet.isLowerSet` | subgoal of subprobability set (untagged) | 0 |
| done | `SubprobValuation::SubprobSet.closed_dSup` | subgoal of V_≤1 (untagged) | 1 |
| done | `SubprobValuation::SubprobValuation.eq_subtype` | subgoal of V_≤1 (untagged) | 0 |
| blocked | `TentParams::TentParams.K0_lt_K` | subgoal of log-tent parameters (Component 4) (untagged) | 1 |
| provisional | `TentParams::TentParams.K0_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.K_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.a1_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.a_lt_K0` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| blocked | `TentParams::TentParams.a_lt_a1` | subgoal of log-tent parameters (Component 4) (untagged) | 1 |
| blocked | `WPlusReal::WPlusReal.continuous` | subgoal of WPlusReal (untagged) | 1 |
| done | `WayBelow::WayBelow.le` | subgoal of way-below ≪ | 0 |
| done | `WayBelow::WayBelow.le_trans` | subgoal of way-below ≪ | 0 |
| done | `WayBelow::WayBelow.trans_le` | subgoal of way-below ≪ | 0 |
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
| done | `dirac::dirac.apply` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.directed_image` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.is_valuation` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.le_dSup_image` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.le_iff` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.smul_wayBelow_of_wayBelow` | subgoal of Jones Lemma 4.11 ⇐ | 0 |
| done | `dirac::dirac.wayBelow_of_smul_wayBelow` | subgoal of Jones Lemma 4.11 ⇒ | 0 |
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
| done | `openDiff::openDiff.add_split` | subgoal of Jones §5.1 note | 0 |
| done | `openDiff::openDiff.boolean_atoms_sum` | subgoal of Jones Lemma 5.3 / errata note 4 | 0 |
| done | `openDiff::openDiff.boolean_atoms_sum_finset` | subgoal of Jones Lemma 5.3 / errata note 4 | 0 |
| done | `openDiff::openDiff.chain_mono` | subgoal of Jones §5.1 note | 0 |
| done | `openDiff::openDiff.eq_union_sub` | subgoal of Jones §5.1 / §3.9 note | 0 |
| done | `openDiff::openDiff.eq_zero_of_subset` | subgoal of Jones §5.1 note | 0 |
| done | `openDiff::openDiff.le_left` | subgoal of Jones §5.1 note | 0 |
| done | `openDiff::openDiff.mono_left` | subgoal of Jones §5.1 note | 0 |
| done | `openDiff::openDiff.split` | subgoal of Jones Lemma 5.3 / errata note 4 | 0 |
| done | `openDiff::openDiff.telescope_chain` | subgoal of Jones §5.1 note | 0 |
| done | `openDiff::openDiff.telescope_pair` | subgoal of Jones §5.1 note | 0 |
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
| done | `pushforward::pushforward.scott` | subgoal of pushforward | 0 |
| blocked | `sqFamily::sqFamily.directed` | subgoal of square family {h²} (untagged) | 1 |
| blocked | `sqFamily::sqFamily.dominated_pair` | subgoal of square family {h²} (untagged) | 1 |
| blocked | `sqFamily::sqFamily.fs` | subgoal of square family {h²} (untagged) | 1 |
| blocked | `sqFamily::sqFamily.isLUB` | subgoal of square family {h²} (untagged) | 1 |
| done | `sqFamily::sqFamily.nonempty` | subgoal of square family {h²} (untagged) | 0 |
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
| done | `ContinuousDcpo` | continuous dcpo | 0 |  |
| done | `Dcpo` | dcpo (unpointed) | 0 |  |
| done | `DirectedHelpers` |  | 0 |  |
| done | `IsFSDomain` | FS-domain | 0 |  |
| done | `IsFinitelySeparated` | finitely separated map | 0 |  |
| done | `ScottContinuous` | Scott continuity | 0 |  |
| done | `ScottOpen` | Scott topology | 0 |  |
| done | `WayBelow` | way-below ≪ | 0 |  |

### Continuous valuations

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `ContValuation` | continuous valuation V | 0 |  |
| done | `Dissection` | dissection (Jones §5.1) | 0 |  |
| blocked | `IsSimpleValuation` | simple valuations | 1 | `IsSimpleValuation::IsSimpleValuation.basis_interpolation` |
| done | `ProbValuation` | V_1 | 0 |  |
| done | `SubprobSet` | subprobability set | 0 |  |
| blocked | `SubprobValuation` | V_≤1 | 1 | `IsSimpleValuation` |
| blocked | `cellVal` |  | 3 | `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `anchor`, `cellC`, `cellVal::cellVal.le_A`, `cellVal::cellVal.univ`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep` |
| blocked | `diffVal` |  | 6 | `IsSimpleValuation`, `SubprobValuation`, `diffVal::diffVal.modular`, `diffVal::diffVal.mono`, `diffVal::diffVal.scott`, `diffVal::diffVal.strict`, `diffVal::diffVal.telescoping_inter` |
| done | `dirac` | Dirac δ_x | 0 |  |
| done | `openDiff` | crescent mass δ_μ (Jones §5.1) | 0 |  |
| done | `pushforward` | pushforward g_*μ | 0 |  |

### Profile–anchor decomposition

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| provisional | `ProfileData` | profile–anchor data (Component 2) | 0 | `IsSimpleValuation`, `SubprobValuation`, `anchor`, `anchor::anchor.cell_dom`, `anchor::anchor.upper_dom`, `cellC`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep` |
| blocked | `anchor` |  | 5 | `IsSimpleValuation`, `SubprobValuation`, `anchor::anchor.cell_dom`, `anchor::anchor.mem_scottOpen_imp_A_sub`, `anchor::anchor.not_mem_scottOpen_imp_C_disjoint`, `anchor::anchor.upper_dom`, `cellC`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep` |
| provisional | `cellC` |  | 0 | `IsSimpleValuation`, `SubprobValuation`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange` |
| blocked | `openA` |  | 6 | `IsSimpleValuation`, `SubprobValuation`, `diffVal`, `openA::openA.antitone`, `openA::openA.preimage_insert_union`, `openA::openA.preimage_inter_eq_B`, `openA::openA.sdiff_B_eq_C`, `openA::openA.subset_B_of_ssubset`, `preimageUpperScottOpen`, `profile`, `profileRange` |
| blocked | `openB` |  | 2 | `IsSimpleValuation`, `SubprobValuation`, `diffVal`, `openA`, `openB::openB.subset_A`, `preimageUpperScottOpen`, `profile`, `profileRange` |
| blocked | `preimageUpperScottOpen` |  | 1 | `IsSimpleValuation`, `SubprobValuation`, `diffVal`, `profile`, `profileRange` |
| blocked | `profile` |  | 7 | `IsSimpleValuation`, `SubprobValuation`, `diffVal`, `profile::profile.attains_dSup`, `profile::profile.exists_mem_of_dSup`, `profile::profile.mem_iff`, `profile::profile.mono`, `profile::profile.not_mem_iff`, `profile::profile.subset_sep` |
| blocked | `profileRange` |  | 2 | `IsSimpleValuation`, `SubprobValuation`, `diffVal`, `profile`, `profileRange::profileRange.mem_iff` |
| blocked | `profileRep` |  | 2 | `IsSimpleValuation`, `SubprobValuation`, `cellC`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep::profileRep.spec` |

### Logarithmic tent & buffers

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `FPlus` |  | 5 | `FPlus::FPlus.bound`, `FPlus::FPlus.continuous`, `FPlus::FPlus.cross_transport_comp`, `FPlus::FPlus.mono`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiReal`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `FPlusReal` |  | 2 | `FPlusReal::FPlusReal.continuous`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `wPlusReal`, `wTentReal` |
| blocked | `TentParams` | log-tent parameters (Component 4) | 2 | `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams::TentParams.K0_lt_K`, `TentParams::TentParams.K0_pos`, `TentParams::TentParams.K_pos`, `TentParams::TentParams.a1_pos`, `TentParams::TentParams.a_lt_K0`, `TentParams::TentParams.a_lt_a1`, `anchor`, `cellC`, `cellVal`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep` |
| blocked | `WPlusReal` |  | 2 | `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal::WPlusReal.continuous`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `wPlusReal`, `wTentReal` |
| blocked | `clamp` |  | 3 | `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `anchor`, `cellC`, `cellVal`, `clamp::clamp.continuous`, `clamp::clamp.ofReal_le`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep` |
| blocked | `psiBuf` |  | 6 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf::TentParams.zero_le_a_vanishes`, `psiBuf::psiBuf.bound`, `psiBuf::psiBuf.continuous`, `psiBuf::psiBuf.mono`, `psiBuf::psiBuf.self_taper_comp`, `psiReal`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `psiReal` |  | 2 | `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiReal::psiReal.continuous`, `wPlusReal`, `wTentReal` |
| blocked | `wPlus` |  | 5 | `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiReal`, `wPlus::wPlus.continuous`, `wPlus::wPlus.eq_one_on_plateau`, `wPlus::wPlus.le_one`, `wPlus::wPlus.nonneg`, `wPlusReal`, `wTentReal` |
| blocked | `wPlusReal` |  | 2 | `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `wPlusReal::wPlusReal.continuous` |
| blocked | `wTent` |  | 5 | `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiReal`, `wPlus`, `wPlusReal`, `wTent::wTent.continuous`, `wTent::wTent.eq_one_on_plateau`, `wTent::wTent.le_one`, `wTent::wTent.nonneg`, `wTentReal` |
| blocked | `wTentReal` |  | 2 | `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `wPlusReal`, `wTentReal::wTentReal.continuous` |

### Approximating operator Q

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `activeProfiles` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `anchorBound` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `anchorCoeff` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `approxOp` | approximating operator Q (Component 5) | 13 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `anchorCoeff`, `approxOp::approxOp.apply`, `approxOp::approxOp.eq_ofReal_of_finite`, `approxOp::approxOp.ge_on_plateau`, `approxOp::approxOp.ge_sum_rawTerm`, `approxOp::approxOp.le_anchorBound`, `approxOp::approxOp.le_capacity`, `approxOp::approxOp.mono`, `approxOp::approxOp.mono_atom_add`, `approxOp::approxOp.mono_of_simple_wayBelow`, `approxOp::approxOp.mono_simple`, `approxOp::approxOp.mono_upward_move`, `approxOp::approxOp.tendsto_along_directed`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `approxOpReal` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `cellPushReal` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `coeffMax` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `anchorCoeff`, `cellC`, `cellVal`, `clamp`, `diffVal`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `eta` |  | 5 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `eta::eta.nonneg`, `eta::eta.one_sub_pos`, `eta::eta.one_sub_sq_pos`, `eta::eta.pos_of_nonempty`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `gridMesh` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `gridVal` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellC`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `indReal` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `kappa` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `eta`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `rawCoeff` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `rawTerm` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `anchor`, `cellC`, `cellVal`, `clamp`, `diffVal`, `eta`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `sqFamily` | square family {h²} | 4 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily::sqFamily.directed`, `sqFamily::sqFamily.dominated_pair`, `sqFamily::sqFamily.fs`, `sqFamily::sqFamily.isLUB`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

### Proof components 1–7

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `Component1` | Component 1: square saturation | 1 | `Component1::batch_reaching_list`, `Component1::component1_square_saturation`, `FPlus`, `FPlusReal`, `IsSimpleValuation`, `Misc`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component2` | Component 2: profiles | 4 | `Component1`, `Component2::cell_dom_aux`, `Component2::upper_dom_aux`, `Component2::upper_union_A_subset_of_anchors_mem`, `FPlus`, `FPlusReal`, `IsSimpleValuation`, `Misc`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component3` | Component 3: cell valuations | 7 | `Component1`, `Component2`, `Component3::ScottOpen.upper_preimage`, `Component3::component3_anchor_dom`, `Component3::component3_pushforward_sum`, `Component3::component3_telescoping`, `Component3::ennreal_eq_add_tsub_of_add_eq`, `Component3::finset_exists_minimal_subset`, `Component3::upper_erase_minimal_props`, `FPlus`, `FPlusReal`, `IsSimpleValuation`, `Misc`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component5` | Component 5: capacity & separation | 4 | `Component1`, `Component2`, `Component3`, `Component5::active_upperClosure_props`, `Component5::component5_capacity_and_separation`, `Component5::component5_finite_separation`, `Component5::roundGrid_spec`, `FPlus`, `FPlusReal`, `IsSimpleValuation`, `Misc`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component6` | Component 6: Scott continuity of Q | 9 | `Component1`, `Component2`, `Component3`, `Component5`, `Component6::atom_add_updates`, `Component6::cell_self_taper_le`, `Component6::component6_elementary_transport`, `Component6::component6_scott_continuous`, `Component6::directed_subtype_atTop_neBot`, `Component6::eval_tendsto_of_dSup`, `Component6::splitting_lemma_simple`, `Component6::upward_move_updates_eq`, `Component6::upward_move_updates_ssubset`, `FPlus`, `FPlusReal`, `IsSimpleValuation`, `Misc`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component7` | Component 7: batch reaching | 5 | `Component1`, `Component2`, `Component3`, `Component5`, `Component6`, `Component7::TentParams.choose`, `Component7::component7_batch_reaching`, `Component7::fin_batch_fs_pushforward_reach`, `Component7::finset_pos_min_and_max`, `Component7::single_fs_pushforward_reach`, `FPlus`, `FPlusReal`, `IsSimpleValuation`, `Misc`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

### Main theorems

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `Main` | Main theorems (V, V_≤1, V_1) | 5 | `Component1`, `Component2`, `Component3`, `Component5`, `Component6`, `Component7`, `FPlus`, `FPlusReal`, `IsSimpleValuation`, `Main::V_isFS`, `Main::V_le_one_isFS`, `Main::V_one_isFS_of_pointed`, `Main::V_one_twoPoint_not_FS`, `Main::prob_retract_of_subprob`, `Misc`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

### Auxiliary

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `Misc` |  | 1 | `FPlus`, `FPlusReal`, `IsSimpleValuation`, `Misc::mul_log_div_le_sub`, `ProfileData`, `SubprobValuation`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellC`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `diffVal`, `eta`, `gridMesh`, `gridVal`, `indReal`, `kappa`, `openA`, `openB`, `preimageUpperScottOpen`, `profile`, `profileRange`, `profileRep`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

