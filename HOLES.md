# Proof holes (Goubault-Larrecq Problem 2.1 / GoubaultLarrecq21)

File-level inventory of Lean modules. A module is **done** only if it is listed in `VERIFIED` in `scripts/build_holes.py`, all hard import-deps are done, **and** the file contains no `sorry`. A subgoal is **done** exactly when `sorryAx` is not among its `#print axioms` (recorded by `scripts/axioms_check.py` in `holes-axioms.json`); it is **open** if its own body has `sorry`, and **blocked** if it uses `sorry` only through lemmas it cites.

**Updated:** 2026-12-05T09:44:36Z  
**`sorry` occurrences:** 38 · 1 open · 47 blocked · 158 done + 225 provisional (goals + subgoals) · goals {'open': 0, 'blocked': 13, 'provisional': 31, 'done': 28} · subgoals {'open': 1, 'blocked': 34, 'provisional': 194, 'done': 130} · 13 file(s) with `sorry`.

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
| blocked | `approxOp` | approximating operator Q (Component 5) | 5 | `mono`, `mono_simple`, `mono_upward_move`, `mono_of_simple_wayBelow`, `tendsto_along_directed` |

## Open now

_None._

## Subgoals (helper lemmas/defs)

Each helper a goal depends on is its own board node `Module::Name`. Label it by opening its docstring with `**Subgoal** (<paper item>)`.

| Status | Subgoal | Label | `sorry` |
|---|---|---|---|
| blocked | `Component1::batch_reaching_list` | subgoal of Component 1: square saturation (untagged) | 1 |
| provisional | `Component1::component1_square_saturation` | subgoal of Component 1: square saturation (untagged) | 0 |
| provisional | `Component2::cell_dom_aux` | subgoal of Component 2 | 0 |
| provisional | `Component2::upper_dom_aux` | subgoal of Component 2 | 0 |
| provisional | `Component2::upper_union_A_subset_of_anchors_mem` | subgoal of Component 2 | 0 |
| blocked | `Component3::ScottOpen.upper_preimage` | subgoal of Component 3: cell valuations (untagged) | 1 |
| provisional | `Component3::component3_anchor_dom` | subgoal of Component 3 | 0 |
| provisional | `Component3::component3_pushforward_sum` | subgoal of Component 3: cell valuations (untagged) | 0 |
| blocked | `Component3::ennreal_eq_add_tsub_of_add_eq` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component3::finset_exists_minimal_subset` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component3::upper_erase_minimal_props` | subgoal of Component 3: cell valuations (untagged) | 1 |
| blocked | `Component5::active_upperClosure_props` | subgoal of Component 5: capacity & separation (untagged) | 1 |
| blocked | `Component5::component5_capacity_and_separation` | subgoal of Component 5: capacity & separation (untagged) | 1 |
| blocked | `Component5::component5_finite_separation` | subgoal of Component 5: capacity & separation (untagged) | 1 |
| blocked | `Component5::roundGrid_spec` | subgoal of Component 5: capacity & separation (untagged) | 1 |
| blocked | `Component6::component6_elementary_transport` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::component6_scott_continuous` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::directed_subtype_atTop_neBot` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::eval_tendsto_of_dSup` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
| blocked | `Component6::splitting_lemma_simple` | subgoal of Component 6: Scott continuity of Q (untagged) | 1 |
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
| provisional | `FPlus::FPlus.bound` | subgoal of FPlus | 0 |
| provisional | `FPlus::FPlus.continuous` | subgoal of FPlus | 0 |
| provisional | `FPlus::FPlus.cross_transport_comp` | subgoal of FPlus | 0 |
| provisional | `FPlus::FPlus.mono` | subgoal of FPlus | 0 |
| provisional | `FPlusReal::FPlusReal.continuous` | subgoal of FPlusReal | 0 |
| provisional | `FPlusReal::FPlusReal.cross_transport` | subgoal of FPlusReal | 0 |
| provisional | `FPlusReal::FPlusReal.diagonal_le_b_mul_R` | subgoal of FPlusReal (untagged) | 0 |
| provisional | `FPlusReal::FPlusReal.diagonal_le_cap` | subgoal of FPlusReal (untagged) | 0 |
| provisional | `FPlusReal::FPlusReal.eq_zero_of_le_a` | subgoal of FPlusReal | 0 |
| provisional | `FPlusReal::FPlusReal.le_b_mul_R` | subgoal of FPlusReal | 0 |
| provisional | `FPlusReal::FPlusReal.le_cap` | subgoal of FPlusReal | 0 |
| provisional | `FPlusReal::FPlusReal.le_diag` | subgoal of FPlusReal (untagged) | 0 |
| provisional | `FPlusReal::FPlusReal.mono_left` | subgoal of FPlusReal (untagged) | 0 |
| provisional | `FPlusReal::FPlusReal.mono_right` | subgoal of FPlusReal (untagged) | 0 |
| provisional | `FPlusReal::FPlusReal.nonneg` | subgoal of FPlusReal (untagged) | 0 |
| done | `IsFSDomain::IsFSDomain.closed_under_retract` | subgoal of FS-domain (untagged) | 0 |
| done | `IsFSDomain::IsFSDomain.dcpo_of_isLowerSet` | subgoal of FS-domain | 0 |
| done | `IsFSDomain::IsFSDomain.subdcpo_of_isLowerSet` | subgoal of FS-domain (untagged) | 0 |
| done | `IsFinitelySeparated::IsFinitelySeparated.comp_self` | subgoal of finitely separated map | 0 |
| done | `IsFinitelySeparated::IsFinitelySeparated.le_id` | subgoal of finitely separated map | 0 |
| done | `IsFinitelySeparated::IsFinitelySeparated.wayBelow` | subgoal of finitely separated map | 0 |
| done | `IsSimpleValuation::IsSimpleValuation.basis_interpolation` | subgoal of Jones / Jung–Tix | 0 |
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
| provisional | `ProfileData::ProfileData.B_sub_A` | subgoal of profile–anchor data (Component 2) (untagged) | 0 |
| provisional | `ProfileData::ProfileData.h_le_of_ssubset` | subgoal of ProfileData | 0 |
| provisional | `ProfileData::ProfileData.k_eq_profile` | subgoal of profile–anchor data (Component 2) (untagged) | 0 |
| provisional | `ProfileData::ProfileData.mem_R` | subgoal of profile–anchor data (Component 2) (untagged) | 0 |
| provisional | `ProfileData::ProfileData.preimage_insert_union_A` | subgoal of ProfileData | 0 |
| provisional | `ProfileData::ProfileData.preimage_inter_A_eq_B` | subgoal of ProfileData | 0 |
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
| done | `SubprobValuation::SubprobSet.closed_dSup` | subgoal of V_≤1 (untagged) | 0 |
| done | `SubprobValuation::SubprobValuation.eq_subtype` | subgoal of V_≤1 (untagged) | 0 |
| done | `SubprobValuation::SubprobValuation.wayBelow_basis` | subgoal of V_≤1 (untagged) | 0 |
| done | `SubprobValuation::SubprobValuation.wayBelow_of_ambient` | subgoal of V_≤1 (untagged) | 0 |
| provisional | `TentParams::TentParams.K0_lt_K` | subgoal of TentParams | 0 |
| provisional | `TentParams::TentParams.K0_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.K_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.a1_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.a_lt_K0` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| provisional | `TentParams::TentParams.a_lt_a1` | subgoal of TentParams | 0 |
| provisional | `WPlusReal::WPlusReal.WPlusReal_at_a1` | subgoal of WPlusReal (untagged) | 0 |
| provisional | `WPlusReal::WPlusReal.W_minus_w_mul` | subgoal of WPlusReal (untagged) | 0 |
| provisional | `WPlusReal::WPlusReal.antiderivOn` | subgoal of WPlusReal (untagged) | 0 |
| provisional | `WPlusReal::WPlusReal.antideriv_at_a1` | subgoal of WPlusReal (untagged) | 0 |
| provisional | `WPlusReal::WPlusReal.continuous` | subgoal of WPlusReal | 0 |
| provisional | `WPlusReal::WPlusReal.convex_upper` | subgoal of WPlusReal | 0 |
| provisional | `WPlusReal::WPlusReal.eq_of_mem_frontier_Iic` | subgoal of WPlusReal (untagged) | 0 |
| provisional | `WPlusReal::WPlusReal.eq_zero_of_le_a` | subgoal of WPlusReal (untagged) | 0 |
| provisional | `WPlusReal::WPlusReal.mul_log_div_le_sub` | subgoal of WPlusReal (untagged) | 0 |
| done | `WayBelow::WayBelow.le` | subgoal of way-below ≪ | 0 |
| done | `WayBelow::WayBelow.le_trans` | subgoal of way-below ≪ | 0 |
| done | `WayBelow::WayBelow.trans_le` | subgoal of way-below ≪ | 0 |
| provisional | `activeProfiles::activeProfiles.mem_iff` | subgoal of activeProfiles (untagged) | 0 |
| provisional | `activeProfiles::activeProfiles.upperClosure_props` | subgoal of activeProfiles | 0 |
| done | `anchor::anchor.cell_dom` | subgoal of anchor | 0 |
| open | `anchor::anchor.h_le_of_ssubset` | subgoal of anchor | 1 |
| done | `anchor::anchor.mem_scottOpen_imp_A_sub` | subgoal of anchor | 0 |
| done | `anchor::anchor.not_mem_scottOpen_imp_C_disjoint` | subgoal of anchor | 0 |
| done | `anchor::anchor.upper_dom` | subgoal of anchor | 0 |
| done | `anchor::cell_dom_aux` | subgoal of anchor (untagged) | 0 |
| done | `anchor::upper_dom_aux` | subgoal of anchor (untagged) | 0 |
| provisional | `anchorBound::anchorBound.apply` | subgoal of anchorBound | 0 |
| provisional | `anchorBound::anchorBound.apply_eq_sum_active` | subgoal of anchorBound | 0 |
| provisional | `anchorBound::anchorBound.le_capacity` | subgoal of anchorBound | 0 |
| provisional | `anchorCoeff::anchorCoeff.nonneg` | subgoal of anchorCoeff | 0 |
| provisional | `approxOp::approxOp.apply` | subgoal of approxOp | 0 |
| provisional | `approxOp::approxOp.dirac_apply_nonneg` | subgoal of approxOp | 0 |
| provisional | `approxOp::approxOp.eq_ofReal_of_finite` | subgoal of approxOp | 0 |
| provisional | `approxOp::approxOp.finset_sum_ofReal` | subgoal of approximating operator Q (Component 5) (untagged) | 0 |
| provisional | `approxOp::approxOp.ge_on_plateau` | subgoal of approxOp | 0 |
| provisional | `approxOp::approxOp.ge_sum_rawTerm` | subgoal of approxOp | 0 |
| provisional | `approxOp::approxOp.le_anchorBound` | subgoal of approxOp | 0 |
| provisional | `approxOp::approxOp.le_capacity` | subgoal of approxOp | 0 |
| blocked | `approxOp::approxOp.mono` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| provisional | `approxOp::approxOp.mono_atom_add` | subgoal of approxOp | 0 |
| blocked | `approxOp::approxOp.mono_of_simple_wayBelow` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.mono_simple` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.mono_upward_move` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| blocked | `approxOp::approxOp.tendsto_along_directed` | subgoal of approximating operator Q (Component 5) (untagged) | 1 |
| provisional | `atomAddUpdates::A_lt_top_of_univ_lt` | subgoal of atomAddUpdates (untagged) | 0 |
| provisional | `atomAddUpdates::atom_add_updates` | subgoal of Component 6 | 0 |
| provisional | `atomAddUpdates::cellVal_le_atom_add` | subgoal of atomAddUpdates (untagged) | 0 |
| provisional | `atomAddUpdates::diffVal_le_atom_add` | subgoal of atomAddUpdates (untagged) | 0 |
| provisional | `atomAddUpdates::profile_mass_le_atom_add` | subgoal of atomAddUpdates (untagged) | 0 |
| done | `cellC::openA.antitone` | subgoal of openA | 0 |
| done | `cellC::openA.preimage_insert_union` | subgoal of openA | 0 |
| done | `cellC::openA.preimage_inter_eq_B` | subgoal of openA | 0 |
| done | `cellC::openA.sdiff_B_eq_C` | subgoal of openA | 0 |
| done | `cellC::openA.subset_B_of_ssubset` | subgoal of openA | 0 |
| provisional | `cellPushReal::cellPushReal.bounds` | subgoal of cellPushReal | 0 |
| provisional | `cellPushReal::cellPushReal.le_mass_mul_ind` | subgoal of cellPushReal | 0 |
| provisional | `cellPushReal::cellPushReal.nonneg` | subgoal of cellPushReal | 0 |
| provisional | `cellPushReal::cellPushReal.pushforward_eq_ofReal` | subgoal of cellPushReal | 0 |
| provisional | `cellSelfTaperLe::cell_self_taper_le` | subgoal of Component 6 | 0 |
| provisional | `cellVal::anchor_dom` | subgoal of Component 3 | 0 |
| provisional | `cellVal::cellVal.le_A` | subgoal of cellVal | 0 |
| provisional | `cellVal::cellVal.univ` | subgoal of cellVal | 0 |
| provisional | `clamp::clamp.clamp_eq_of_ofReal_le` | subgoal of clamp (untagged) | 0 |
| provisional | `clamp::clamp.continuous` | subgoal of clamp | 0 |
| provisional | `clamp::clamp.le_of_le_ofReal` | subgoal of clamp | 0 |
| provisional | `clamp::clamp.min_ofReal_ne_top` | subgoal of clamp (untagged) | 0 |
| provisional | `clamp::clamp.mono` | subgoal of clamp | 0 |
| provisional | `clamp::clamp.nonneg` | subgoal of clamp (untagged) | 0 |
| provisional | `clamp::clamp.ofReal` | subgoal of clamp | 0 |
| provisional | `clamp::clamp.ofReal_le` | subgoal of clamp | 0 |
| provisional | `component3PushforwardSum::component3_pushforward_sum` | subgoal of Component 3 | 0 |
| provisional | `component3Telescoping::component3_telescoping` | subgoal of Component 3 | 0 |
| done | `diffVal::diffVal.modular` | subgoal of Component 3 / Layer 3.2b | 0 |
| done | `diffVal::diffVal.mono` | subgoal of Component 3 / Layer 3.2a | 0 |
| done | `diffVal::diffVal.scott` | subgoal of Component 3 / Layer 3.2 | 0 |
| done | `diffVal::diffVal.strict` | subgoal of Component 3 / Layer 3.2 | 0 |
| done | `dirac::dirac.apply` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.apply_eq` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.directed_image` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.is_valuation` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.le_dSup_image` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.le_iff` | subgoal of Dirac δ_x | 0 |
| done | `dirac::dirac.smul_wayBelow_of_wayBelow` | subgoal of Jones Lemma 4.11 ⇐ | 0 |
| done | `dirac::dirac.wayBelow_of_smul_wayBelow` | subgoal of Jones Lemma 4.11 ⇒ | 0 |
| done | `ennrealEqAddTsubOfAddEq::ennreal_eq_add_tsub_of_add_eq` | subgoal of Component 3 | 0 |
| provisional | `eta::eta.nonneg` | subgoal of eta | 0 |
| provisional | `eta::eta.one_sub_pos` | subgoal of eta | 0 |
| provisional | `eta::eta.one_sub_sq_pos` | subgoal of eta | 0 |
| provisional | `eta::eta.pos_of_nonempty` | subgoal of eta | 0 |
| done | `finsetExistsMinimalSubset::finset_exists_minimal_subset` | subgoal of Component 3 | 0 |
| done | `indReal::indReal.dirac_apply_eq` | subgoal of indReal | 0 |
| done | `indReal::indReal.nonneg` | subgoal of indReal (untagged) | 0 |
| provisional | `kappa::kappa.le_linear` | subgoal of kappa | 0 |
| provisional | `kappa::kappa.nonneg` | subgoal of kappa | 0 |
| done | `openB::openB.subset_A` | subgoal of openB | 0 |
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
| done | `profile::profile.attains_dSup` | subgoal of profile | 0 |
| done | `profile::profile.exists_mem_of_dSup` | subgoal of profile | 0 |
| done | `profile::profile.mem_iff` | subgoal of profile | 0 |
| done | `profile::profile.mono` | subgoal of profile | 0 |
| done | `profile::profile.not_mem_iff` | subgoal of profile | 0 |
| done | `profile::profile.subset_sep` | subgoal of profile | 0 |
| done | `profileRange::profileRange.mem_iff` | subgoal of profileRange | 0 |
| done | `profileRep::profileRep.spec` | subgoal of profileRep | 0 |
| provisional | `psiBuf::TentParams.zero_le_a_vanishes` | subgoal of TentParams | 0 |
| provisional | `psiBuf::psiBuf.bound` | subgoal of psiBuf | 0 |
| provisional | `psiBuf::psiBuf.continuous` | subgoal of psiBuf | 0 |
| provisional | `psiBuf::psiBuf.mono` | subgoal of psiBuf | 0 |
| provisional | `psiBuf::psiBuf.self_taper_comp` | subgoal of psiBuf | 0 |
| provisional | `psiReal::psiReal.continuous` | subgoal of psiReal | 0 |
| provisional | `psiReal::psiReal.eq_cap_of_K_le` | subgoal of psiReal (untagged) | 0 |
| provisional | `psiReal::psiReal.eq_of_Icc` | subgoal of psiReal (untagged) | 0 |
| provisional | `psiReal::psiReal.eq_zero_of_le_K0` | subgoal of psiReal (untagged) | 0 |
| provisional | `psiReal::psiReal.le_b_mul` | subgoal of psiReal (untagged) | 0 |
| provisional | `psiReal::psiReal.le_cap` | subgoal of psiReal (untagged) | 0 |
| provisional | `psiReal::psiReal.mono` | subgoal of psiReal (untagged) | 0 |
| provisional | `psiReal::psiReal.nonneg` | subgoal of psiReal (untagged) | 0 |
| provisional | `psiReal::psiReal.self_taper` | subgoal of psiReal | 0 |
| done | `pushforward::pushforward.add` | subgoal of pushforward g_*μ (untagged) | 0 |
| done | `pushforward::pushforward.apply_eq_of_forall_eq` | subgoal of pushforward g_*μ (untagged) | 0 |
| done | `pushforward::pushforward.le_apply_of_forall_le` | subgoal of pushforward g_*μ (untagged) | 0 |
| done | `pushforward::pushforward.scott` | subgoal of pushforward | 0 |
| provisional | `rawCoeff::rawCoeff.le_beta` | subgoal of rawCoeff | 0 |
| provisional | `rawCoeff::rawCoeff.nonneg` | subgoal of rawCoeff | 0 |
| provisional | `rawTerm::rawTerm.apply_of_lt_K` | subgoal of rawTerm | 0 |
| provisional | `rawTerm::rawTerm.le_anchor` | subgoal of rawTerm | 0 |
| blocked | `sqFamily::sqFamily.directed` | subgoal of square family {h²} (untagged) | 1 |
| blocked | `sqFamily::sqFamily.dominated_pair` | subgoal of square family {h²} (untagged) | 1 |
| blocked | `sqFamily::sqFamily.fs` | subgoal of square family {h²} (untagged) | 1 |
| blocked | `sqFamily::sqFamily.isLUB` | subgoal of square family {h²} (untagged) | 1 |
| provisional | `sqFamily::sqFamily.nonempty` | subgoal of square family {h²} (untagged) | 0 |
| provisional | `telescopingInter::telescoping_inter` | subgoal of Component 3 | 0 |
| provisional | `upperEraseMinimalProps::upper_erase_minimal_props` | subgoal of Component 3 | 0 |
| provisional | `upperPreimageScottOpen::upper_preimage_scottOpen` | subgoal of Component 3 | 0 |
| provisional | `upwardMoveUpdates::A_lt_top_of_univ_lt` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::A_sub_A_of_subset` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_add_cancel_sandwich` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_add_le_of_le_sub` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_add_right_tsub` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_add_tsub_eq_tsub_add` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_dirac_mass_sub_cancel` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_sub_cancel_sandwich` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_tsub_cancel_add_right` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_tsub_eq_tsub_add_tsub` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_tsub_rearrange_add` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ENNReal_tsub_unpack` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::cellPushReal_eq_of_diffVal_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::cellVal_le_upward_k_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::diffVal_eq_upward_at_S` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::diffVal_eq_upward_at_T` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::diffVal_eq_upward_neutral` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::diffVal_le_upward_k_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::dirac_eq_on_profile_A` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::dirac_x_le_dirac_y_on_A` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ffx_le_ffy` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::ffy_le_ffx_of_ssubset` | subgoal of upward moves | 0 |
| provisional | `upwardMoveUpdates::hT_mem_U_of_ffy_mem_U` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::interBI_subset_interAI` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::le_mass_of_move_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_AI_of_mem_AI` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_A_neutral_dirac_balance` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_A_x_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_A_y_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_A_y_of_mem_A_x` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_B_x_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_B_y_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_inter_carrier_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_profile_A_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::mem_profile_B_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::not_mem_inter_of_not_mem_left` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::profile_mass_add_T` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::profile_mass_antitone` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::profile_mass_eq_of_k_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::profile_mass_le_move` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::profile_mass_move` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::upward_cellPush_S` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::upward_cellPush_T` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::upward_cellPush_neutral` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::upward_move_updates_eq` | subgoal of Component 6 | 0 |
| provisional | `upwardMoveUpdates::upward_move_updates_ssubset` | subgoal of Component 6 | 0 |
| provisional | `upwardMoveUpdates::x_not_mem_B_S` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::y_mem_B_S` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::y_mem_preimage_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `upwardMoveUpdates::μ'_profile_lt_of_μ_lt` | subgoal of upwardMoveUpdates (untagged) | 0 |
| provisional | `wPlus::wPlus.continuous` | subgoal of wPlus | 0 |
| provisional | `wPlus::wPlus.eq_one_on_plateau` | subgoal of wPlus | 0 |
| provisional | `wPlus::wPlus.le_one` | subgoal of wPlus (untagged) | 0 |
| provisional | `wPlus::wPlus.nonneg` | subgoal of wPlus (untagged) | 0 |
| provisional | `wPlusReal::wPlusReal.b_mul_log_a1_a` | subgoal of wPlusReal (untagged) | 0 |
| provisional | `wPlusReal::wPlusReal.continuous` | subgoal of wPlusReal | 0 |
| provisional | `wPlusReal::wPlusReal.eq_log_of_mem_Ioo` | subgoal of wPlusReal (untagged) | 0 |
| provisional | `wPlusReal::wPlusReal.eq_of_mem_frontier_Iic` | subgoal of wPlusReal (untagged) | 0 |
| provisional | `wPlusReal::wPlusReal.eq_one_of_ge_a1` | subgoal of wPlusReal (untagged) | 0 |
| provisional | `wPlusReal::wPlusReal.eq_one_of_gt_a1` | subgoal of wPlusReal (untagged) | 0 |
| provisional | `wPlusReal::wPlusReal.eq_zero_of_le_a` | subgoal of wPlusReal (untagged) | 0 |
| provisional | `wPlusReal::wPlusReal.le_one` | subgoal of wPlusReal (untagged) | 0 |
| provisional | `wPlusReal::wPlusReal.min_a1` | subgoal of wPlusReal (untagged) | 0 |
| provisional | `wPlusReal::wPlusReal.mono` | subgoal of wPlusReal | 0 |
| provisional | `wPlusReal::wPlusReal.nonneg` | subgoal of wPlusReal (untagged) | 0 |
| provisional | `wTent::wTent.clamp_eq_toReal_of_le_ofReal_K0` | subgoal of wTent (untagged) | 0 |
| provisional | `wTent::wTent.continuous` | subgoal of wTent | 0 |
| provisional | `wTent::wTent.eq_one_on_plateau` | subgoal of wTent (untagged) | 0 |
| provisional | `wTent::wTent.eq_zero_of_ofReal_K_le` | subgoal of wTent | 0 |
| provisional | `wTent::wTent.le_one` | subgoal of wTent (untagged) | 0 |
| provisional | `wTent::wTent.nonneg` | subgoal of wTent (untagged) | 0 |
| provisional | `wTentReal::wTentReal.a1_le_K0` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.antitone_on_Ici_K0` | subgoal of wTentReal | 0 |
| provisional | `wTentReal::wTentReal.b_mul_log_K_K0` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.continuous` | subgoal of wTentReal | 0 |
| provisional | `wTentReal::wTentReal.eq_log_on_Icc` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.eq_of_mem_frontier_Iic` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.eq_one_of_mem_plateau` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.eq_wPlus_of_le_K0` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.eq_zero_of_K_le` | subgoal of wTentReal | 0 |
| provisional | `wTentReal::wTentReal.eq_zero_of_le_a` | subgoal of wTentReal | 0 |
| provisional | `wTentReal::wTentReal.le_one` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.le_wPlus` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.mono_on_Iic_K0` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.nonneg` | subgoal of wTentReal (untagged) | 0 |
| provisional | `wTentReal::wTentReal.wPlusReal_eq_one_of_ge_a1` | subgoal of wTentReal (untagged) | 0 |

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
| done | `IsSimpleValuation` | simple valuations | 0 |  |
| done | `ProbValuation` | V_1 | 0 |  |
| done | `SubprobSet` | subprobability set | 0 |  |
| done | `SubprobValuation` | V_≤1 | 0 |  |
| provisional | `cellVal` |  | 0 | `ProfileData`, `ProfileData::ProfileData.B_sub_A`, `anchor`, `cellVal::anchor_dom`, `cellVal::cellVal.le_A`, `cellVal::cellVal.univ` |
| done | `diffVal` |  | 0 |  |
| done | `dirac` | Dirac δ_x | 0 |  |
| done | `openDiff` | crescent mass δ_μ (Jones §5.1) | 0 |  |
| done | `pushforward` | pushforward g_*μ | 0 |  |

### Profile–anchor decomposition

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| provisional | `ProfileData` | profile–anchor data (Component 2) | 0 | `ProfileData::ProfileData.B_sub_A`, `ProfileData::ProfileData.h_le_of_ssubset`, `ProfileData::ProfileData.k_eq_profile`, `ProfileData::ProfileData.mem_R`, `ProfileData::ProfileData.preimage_insert_union_A`, `ProfileData::ProfileData.preimage_inter_A_eq_B`, `anchor` |
| blocked | `anchor` |  | 1 | `anchor::anchor.h_le_of_ssubset` |
| done | `cellC` |  | 0 |  |
| done | `openA` |  | 0 |  |
| done | `openB` |  | 0 |  |
| done | `preimageUpperScottOpen` |  | 0 |  |
| done | `profile` |  | 0 |  |
| done | `profileRange` |  | 0 |  |
| done | `profileRep` |  | 0 |  |

### Logarithmic tent & buffers

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| provisional | `FPlus` |  | 0 | `FPlus::FPlus.bound`, `FPlus::FPlus.continuous`, `FPlus::FPlus.cross_transport_comp`, `FPlus::FPlus.mono`, `FPlusReal`, `TentParams`, `clamp`, `wTent`, `wTentReal` |
| provisional | `FPlusReal` |  | 0 | `FPlusReal::FPlusReal.continuous`, `FPlusReal::FPlusReal.cross_transport`, `FPlusReal::FPlusReal.diagonal_le_b_mul_R`, `FPlusReal::FPlusReal.diagonal_le_cap`, `FPlusReal::FPlusReal.eq_zero_of_le_a`, `FPlusReal::FPlusReal.le_b_mul_R`, `FPlusReal::FPlusReal.le_cap`, `FPlusReal::FPlusReal.le_diag`, `FPlusReal::FPlusReal.mono_left`, `FPlusReal::FPlusReal.mono_right`, `FPlusReal::FPlusReal.nonneg`, `TentParams`, `WPlusReal`, `wPlusReal`, `wTentReal` |
| provisional | `TentParams` | log-tent parameters (Component 4) | 0 | `ProfileData`, `TentParams::TentParams.K0_lt_K`, `TentParams::TentParams.K0_pos`, `TentParams::TentParams.K_pos`, `TentParams::TentParams.a1_pos`, `TentParams::TentParams.a_lt_K0`, `TentParams::TentParams.a_lt_a1`, `anchor`, `cellVal` |
| provisional | `WPlusReal` |  | 0 | `TentParams`, `WPlusReal::WPlusReal.WPlusReal_at_a1`, `WPlusReal::WPlusReal.W_minus_w_mul`, `WPlusReal::WPlusReal.antiderivOn`, `WPlusReal::WPlusReal.antideriv_at_a1`, `WPlusReal::WPlusReal.continuous`, `WPlusReal::WPlusReal.convex_upper`, `WPlusReal::WPlusReal.eq_of_mem_frontier_Iic`, `WPlusReal::WPlusReal.eq_zero_of_le_a`, `WPlusReal::WPlusReal.mul_log_div_le_sub`, `wPlusReal` |
| provisional | `clamp` |  | 0 | `ProfileData`, `TentParams`, `anchor`, `cellVal`, `clamp::clamp.clamp_eq_of_ofReal_le`, `clamp::clamp.continuous`, `clamp::clamp.le_of_le_ofReal`, `clamp::clamp.min_ofReal_ne_top`, `clamp::clamp.mono`, `clamp::clamp.nonneg`, `clamp::clamp.ofReal`, `clamp::clamp.ofReal_le` |
| provisional | `psiBuf` |  | 0 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `anchor`, `cellVal`, `clamp`, `psiBuf::TentParams.zero_le_a_vanishes`, `psiBuf::psiBuf.bound`, `psiBuf::psiBuf.continuous`, `psiBuf::psiBuf.mono`, `psiBuf::psiBuf.self_taper_comp`, `psiReal`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| provisional | `psiReal` |  | 0 | `TentParams`, `WPlusReal`, `psiReal::psiReal.continuous`, `psiReal::psiReal.eq_cap_of_K_le`, `psiReal::psiReal.eq_of_Icc`, `psiReal::psiReal.eq_zero_of_le_K0`, `psiReal::psiReal.le_b_mul`, `psiReal::psiReal.le_cap`, `psiReal::psiReal.mono`, `psiReal::psiReal.nonneg`, `psiReal::psiReal.self_taper`, `wTentReal` |
| provisional | `wPlus` |  | 0 | `TentParams`, `clamp`, `wPlus::wPlus.continuous`, `wPlus::wPlus.eq_one_on_plateau`, `wPlus::wPlus.le_one`, `wPlus::wPlus.nonneg`, `wPlusReal` |
| provisional | `wPlusReal` |  | 0 | `TentParams`, `wPlusReal::wPlusReal.b_mul_log_a1_a`, `wPlusReal::wPlusReal.continuous`, `wPlusReal::wPlusReal.eq_log_of_mem_Ioo`, `wPlusReal::wPlusReal.eq_of_mem_frontier_Iic`, `wPlusReal::wPlusReal.eq_one_of_ge_a1`, `wPlusReal::wPlusReal.eq_one_of_gt_a1`, `wPlusReal::wPlusReal.eq_zero_of_le_a`, `wPlusReal::wPlusReal.le_one`, `wPlusReal::wPlusReal.min_a1`, `wPlusReal::wPlusReal.mono`, `wPlusReal::wPlusReal.nonneg` |
| provisional | `wTent` |  | 0 | `TentParams`, `clamp`, `wTent::wTent.clamp_eq_toReal_of_le_ofReal_K0`, `wTent::wTent.continuous`, `wTent::wTent.eq_one_on_plateau`, `wTent::wTent.eq_zero_of_ofReal_K_le`, `wTent::wTent.le_one`, `wTent::wTent.nonneg`, `wTentReal` |
| provisional | `wTentReal` |  | 0 | `TentParams`, `wPlusReal`, `wTentReal::wTentReal.a1_le_K0`, `wTentReal::wTentReal.antitone_on_Ici_K0`, `wTentReal::wTentReal.b_mul_log_K_K0`, `wTentReal::wTentReal.continuous`, `wTentReal::wTentReal.eq_log_on_Icc`, `wTentReal::wTentReal.eq_of_mem_frontier_Iic`, `wTentReal::wTentReal.eq_one_of_mem_plateau`, `wTentReal::wTentReal.eq_wPlus_of_le_K0`, `wTentReal::wTentReal.eq_zero_of_K_le`, `wTentReal::wTentReal.eq_zero_of_le_a`, `wTentReal::wTentReal.le_one`, `wTentReal::wTentReal.le_wPlus`, `wTentReal::wTentReal.mono_on_Iic_K0`, `wTentReal::wTentReal.nonneg`, `wTentReal::wTentReal.wPlusReal_eq_one_of_ge_a1` |

### Approximating operator Q

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| provisional | `activeProfiles` |  | 0 | `ProfileData`, `activeProfiles::activeProfiles.mem_iff`, `activeProfiles::activeProfiles.upperClosure_props` |
| provisional | `anchorBound` |  | 0 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound::anchorBound.apply`, `anchorBound::anchorBound.apply_eq_sum_active`, `anchorBound::anchorBound.le_capacity`, `anchorCoeff`, `cellVal`, `clamp`, `coeffMax`, `component3Telescoping`, `eta`, `kappa`, `psiBuf`, `psiReal`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| provisional | `anchorCoeff` |  | 0 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `anchor`, `anchorCoeff::anchorCoeff.nonneg`, `cellVal`, `clamp`, `eta`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `approxOp` | approximating operator Q (Component 5) | 5 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp::approxOp.apply`, `approxOp::approxOp.dirac_apply_nonneg`, `approxOp::approxOp.eq_ofReal_of_finite`, `approxOp::approxOp.finset_sum_ofReal`, `approxOp::approxOp.ge_on_plateau`, `approxOp::approxOp.ge_sum_rawTerm`, `approxOp::approxOp.le_anchorBound`, `approxOp::approxOp.le_capacity`, `approxOp::approxOp.mono`, `approxOp::approxOp.mono_atom_add`, `approxOp::approxOp.mono_of_simple_wayBelow`, `approxOp::approxOp.mono_simple`, `approxOp::approxOp.mono_upward_move`, `approxOp::approxOp.tendsto_along_directed`, `approxOpReal`, `atomAddUpdates`, `cellSelfTaperLe`, `cellVal`, `clamp`, `coeffMax`, `component3PushforwardSum`, `eta`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `upwardMoveUpdates`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| provisional | `approxOpReal` |  | 0 | `FPlus`, `ProfileData`, `TentParams`, `cellPushReal`, `psiBuf`, `wTent` |
| provisional | `cellPushReal` |  | 0 | `ProfileData`, `cellPushReal::cellPushReal.bounds`, `cellPushReal::cellPushReal.le_mass_mul_ind`, `cellPushReal::cellPushReal.nonneg`, `cellPushReal::cellPushReal.pushforward_eq_ofReal`, `cellVal` |
| provisional | `coeffMax` |  | 0 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `anchor`, `anchorCoeff`, `cellVal`, `clamp`, `eta`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| provisional | `eta` |  | 0 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `anchor`, `cellVal`, `clamp`, `eta::eta.nonneg`, `eta::eta.one_sub_pos`, `eta::eta.one_sub_sq_pos`, `eta::eta.pos_of_nonempty`, `psiBuf`, `psiReal`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `gridMesh` |  | 1 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellVal`, `clamp`, `coeffMax`, `eta`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `gridVal` |  | 1 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `cellVal`, `clamp`, `coeffMax`, `eta`, `gridMesh`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| done | `indReal` |  | 0 |  |
| provisional | `kappa` |  | 0 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `anchor`, `cellVal`, `clamp`, `eta`, `kappa::kappa.le_linear`, `kappa::kappa.nonneg`, `psiBuf`, `psiReal`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| provisional | `rawCoeff` |  | 0 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `anchor`, `cellVal`, `clamp`, `eta`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff::rawCoeff.le_beta`, `rawCoeff::rawCoeff.nonneg`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| provisional | `rawTerm` |  | 0 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `anchor`, `cellVal`, `clamp`, `eta`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm::rawTerm.apply_of_lt_K`, `rawTerm::rawTerm.le_anchor`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `sqFamily` | square family {h²} | 4 | `FPlus`, `FPlusReal`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `eta`, `gridMesh`, `gridVal`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily::sqFamily.directed`, `sqFamily::sqFamily.dominated_pair`, `sqFamily::sqFamily.fs`, `sqFamily::sqFamily.isLUB`, `sqFamily::sqFamily.nonempty`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

### Proof components 1–7

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `Component1` | Component 1: square saturation | 1 | `Component1::batch_reaching_list`, `Component1::component1_square_saturation`, `FPlus`, `FPlusReal`, `Misc`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `eta`, `gridMesh`, `gridVal`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component2` | Component 2: profiles | 1 | `Component1`, `Component2::cell_dom_aux`, `Component2::upper_dom_aux`, `Component2::upper_union_A_subset_of_anchors_mem`, `FPlus`, `FPlusReal`, `Misc`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchor::anchor.h_le_of_ssubset`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `eta`, `gridMesh`, `gridVal`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component3` | Component 3: cell valuations | 4 | `Component1`, `Component2`, `Component3::ScottOpen.upper_preimage`, `Component3::component3_anchor_dom`, `Component3::component3_pushforward_sum`, `Component3::ennreal_eq_add_tsub_of_add_eq`, `Component3::finset_exists_minimal_subset`, `Component3::upper_erase_minimal_props`, `FPlus`, `FPlusReal`, `Misc`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `component3PushforwardSum`, `component3Telescoping`, `eta`, `gridMesh`, `gridVal`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component5` | Component 5: capacity & separation | 4 | `Component1`, `Component2`, `Component3`, `Component5::active_upperClosure_props`, `Component5::component5_capacity_and_separation`, `Component5::component5_finite_separation`, `Component5::roundGrid_spec`, `FPlus`, `FPlusReal`, `Misc`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `eta`, `gridMesh`, `gridVal`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component6` | Component 6: Scott continuity of Q | 5 | `Component1`, `Component2`, `Component3`, `Component5`, `Component6::component6_elementary_transport`, `Component6::component6_scott_continuous`, `Component6::directed_subtype_atTop_neBot`, `Component6::eval_tendsto_of_dSup`, `Component6::splitting_lemma_simple`, `FPlus`, `FPlusReal`, `Misc`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `atomAddUpdates`, `cellPushReal`, `cellSelfTaperLe`, `cellVal`, `clamp`, `coeffMax`, `eta`, `gridMesh`, `gridVal`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `upwardMoveUpdates`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |
| blocked | `Component7` | Component 7: batch reaching | 5 | `Component1`, `Component2`, `Component3`, `Component5`, `Component6`, `Component7::TentParams.choose`, `Component7::component7_batch_reaching`, `Component7::fin_batch_fs_pushforward_reach`, `Component7::finset_pos_min_and_max`, `Component7::single_fs_pushforward_reach`, `FPlus`, `FPlusReal`, `Misc`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `eta`, `gridMesh`, `gridVal`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

### Main theorems

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `Main` | Main theorems (V, V_≤1, V_1) | 5 | `Component1`, `Component2`, `Component3`, `Component5`, `Component6`, `Component7`, `FPlus`, `FPlusReal`, `Main::V_isFS`, `Main::V_le_one_isFS`, `Main::V_one_isFS_of_pointed`, `Main::V_one_twoPoint_not_FS`, `Main::prob_retract_of_subprob`, `Misc`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `eta`, `gridMesh`, `gridVal`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

### Auxiliary

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| blocked | `Misc` |  | 1 | `FPlus`, `FPlusReal`, `Misc::mul_log_div_le_sub`, `ProfileData`, `TentParams`, `WPlusReal`, `activeProfiles`, `anchor`, `anchorBound`, `anchorCoeff`, `approxOp`, `approxOpReal`, `cellPushReal`, `cellVal`, `clamp`, `coeffMax`, `eta`, `gridMesh`, `gridVal`, `kappa`, `psiBuf`, `psiReal`, `rawCoeff`, `rawTerm`, `sqFamily`, `wPlus`, `wPlusReal`, `wTent`, `wTentReal` |

