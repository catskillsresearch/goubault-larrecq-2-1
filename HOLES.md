# Proof holes (Goubault-Larrecq Problem 2.1 / GoubaultLarrecq21)

File-level inventory of Lean modules. A module is **done** only if it is listed in `VERIFIED` in `scripts/build_holes.py`, all hard import-deps are done, **and** the file contains no `sorry`. A subgoal is **done** exactly when `sorryAx` is not among its `#print axioms` (recorded by `scripts/axioms_check.py` in `holes-axioms.json`); it is **open** if its own body has `sorry`, and **blocked** if it uses `sorry` only through lemmas it cites.

**Updated:** 2026-12-05T14:48:31Z  
**`sorry` occurrences:** 0 · 0 open · 0 blocked · 500 done + 0 provisional (goals + subgoals) · goals {'open': 0, 'blocked': 0, 'provisional': 0, 'done': 74} · subgoals {'open': 0, 'blocked': 0, 'provisional': 0, 'done': 426} · 0 file(s) with `sorry`.

**Live board:** [`holes.html`](holes.html) (graph embedded; open the file directly).

```bash
python3 scripts/axioms_check.py  # after lake build: #print axioms per subgoal -> holes-axioms.json
python3 scripts/build_holes.py   # refreshes HOLES.md, holes-graph.json, holes-edges.txt, holes.html
scripts/serve_holes.sh           # http://127.0.0.1:8772/holes.html
```

## Paper goals

| Status | Module | Paper | `sorry` | Holes |
|---|---|---|---|---|
| done | `Main` | Main theorems (V, V_≤1, V_1) | 0 |  |
| done | `IsFSDomain` | FS-domain | 0 |  |
| done | `ContValuation` | continuous valuation V | 0 |  |
| done | `approxOp` | approximating operator Q (Component 5) | 0 |  |

## Open now

_None._

## Subgoals (helper lemmas/defs)

Each helper a goal depends on is its own board node `Module::Name`. Label it by opening its docstring with `**Subgoal** (<paper item>)`.

| Status | Subgoal | Label | `sorry` |
|---|---|---|---|
| done | `Component1::component1_square_saturation` | subgoal of Component 1: square saturation (untagged) | 0 |
| done | `Component2::cell_dom_aux` | subgoal of Component 2 | 0 |
| done | `Component2::upper_dom_aux` | subgoal of Component 2 | 0 |
| done | `Component2::upper_union_A_subset_of_anchors_mem` | subgoal of Component 2 | 0 |
| done | `Component3::ScottOpen.upper_preimage` | subgoal of Component 3.4c | 0 |
| done | `Component3::component3_anchor_dom` | subgoal of Component 3 | 0 |
| done | `Component5::active_upperClosure_props` | subgoal of Component 5.3 | 0 |
| done | `Component5::component5_capacity_and_separation` | subgoal of Component 5 | 0 |
| done | `Component5::component5_finite_separation` | subgoal of Component 5.4 | 0 |
| done | `Component5::roundGrid_spec` | subgoal of Component 5.4a | 0 |
| done | `Component6::component6_scott_continuous` | subgoal of Component 6 | 0 |
| done | `Component6::eval_tendsto_of_dSup` | subgoal of Component 6: Scott continuity of Q (untagged) | 0 |
| done | `Component7::TentParams.choose` | subgoal of Component 7.2 | 0 |
| done | `Component7::component7_batch_reaching` | subgoal of Component 7 | 0 |
| done | `Component7::fin_batch_fs_pushforward_reach` | subgoal of Component 7.1b | 0 |
| done | `Component7::finset_pos_min_and_max` | subgoal of Component 7.2b | 0 |
| done | `Component7::single_fs_pushforward_reach` | subgoal of Component 7.1a | 0 |
| done | `ContValuation::ContValuation.congr_carrier` | subgoal of continuous valuation V (untagged) | 0 |
| done | `ContValuation::ContValuation.finsetSum_apply` | subgoal of continuous valuation V (untagged) | 0 |
| done | `ContValuation::ContValuation.finsetSum_exists` | subgoal of continuous valuation V (untagged) | 0 |
| done | `ContinuousDcpo::WayBelow.interpolation` | subgoal of continuous dcpo | 0 |
| done | `Dcpo::Dcpo.dSup_le` | subgoal of dcpo | 0 |
| done | `Dcpo::Dcpo.le_dSup` | subgoal of dcpo | 0 |
| done | `DirectedHelpers::directedOn_finset_ub` | subgoal of directed helpers | 0 |
| done | `DirectedHelpers::directed_finset_cover_cofinal` | subgoal of directed helpers | 0 |
| done | `DirectedHelpers::directed_subtype_atTop_neBot` | subgoal of directed helpers | 0 |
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
| done | `FPlus::FPlus.bound` | subgoal of FPlus | 0 |
| done | `FPlus::FPlus.continuous` | subgoal of FPlus | 0 |
| done | `FPlus::FPlus.cross_transport_comp` | subgoal of FPlus | 0 |
| done | `FPlus::FPlus.mono` | subgoal of FPlus | 0 |
| done | `FPlusReal::FPlusReal.continuous` | subgoal of FPlusReal | 0 |
| done | `FPlusReal::FPlusReal.cross_transport` | subgoal of FPlusReal | 0 |
| done | `FPlusReal::FPlusReal.diagonal_le_b_mul_R` | subgoal of FPlusReal (untagged) | 0 |
| done | `FPlusReal::FPlusReal.diagonal_le_cap` | subgoal of FPlusReal (untagged) | 0 |
| done | `FPlusReal::FPlusReal.eq_zero_of_le_a` | subgoal of FPlusReal | 0 |
| done | `FPlusReal::FPlusReal.le_b_mul_R` | subgoal of FPlusReal | 0 |
| done | `FPlusReal::FPlusReal.le_cap` | subgoal of FPlusReal | 0 |
| done | `FPlusReal::FPlusReal.le_diag` | subgoal of FPlusReal (untagged) | 0 |
| done | `FPlusReal::FPlusReal.mono_left` | subgoal of FPlusReal (untagged) | 0 |
| done | `FPlusReal::FPlusReal.mono_right` | subgoal of FPlusReal (untagged) | 0 |
| done | `FPlusReal::FPlusReal.nonneg` | subgoal of FPlusReal (untagged) | 0 |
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
| done | `Main::DiscreteBool.bernoulli` | subgoal of Unpointed obstruction | 0 |
| done | `Main::DiscreteBool.bernoulli_zero` | subgoal of Unpointed obstruction | 0 |
| done | `Main::DiscreteBool.scott` | subgoal of Unpointed obstruction | 0 |
| done | `Main::V_isFS` | subgoal of Main Theorem A | 0 |
| done | `Main::V_le_one_isFS` | subgoal of Main Theorem B | 0 |
| done | `Main::V_one_isFS_of_pointed` | subgoal of V_one_isFS_of_pointed | 0 |
| done | `Main::V_one_twoPoint_not_FS` | subgoal of Unpointed obstruction | 0 |
| done | `Main::bot_mem_scottOpen_iff_univ` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::cont_dSup_apply` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::dirac_bot_not_univ` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::dirac_bot_univ` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::iSup_image_eq` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::not_isFSDomain_of_infinite_antichain` | subgoal of Unpointed obstruction | 0 |
| done | `Main::probIncl` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::probIncl_coe` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::probIncl_scott` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::prob_coe_dSup` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::prob_retract_of_subprob` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::subprobRetract` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::subprobRetractVal` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::subprobRetractVal_apply` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::subprobRetractVal_of_not_univ` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::subprobRetractVal_of_univ` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::subprobRetract_apply` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::subprobRetract_probIncl` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::subprobRetract_scott` | subgoal of prob_retract_of_subprob | 0 |
| done | `Main::subprob_coe_dSup` | subgoal of prob_retract_of_subprob | 0 |
| done | `Misc::mul_log_div_le_sub` | subgoal of Misc (untagged) | 0 |
| done | `ProfileData::ProfileData.B_sub_A` | subgoal of profile–anchor data (Component 2) (untagged) | 0 |
| done | `ProfileData::ProfileData.k_eq_profile` | subgoal of profile–anchor data (Component 2) (untagged) | 0 |
| done | `ProfileData::ProfileData.mem_R` | subgoal of profile–anchor data (Component 2) (untagged) | 0 |
| done | `ProfileData::ProfileData.preimage_insert_union_A` | subgoal of ProfileData | 0 |
| done | `ProfileData::ProfileData.preimage_inter_A_eq_B` | subgoal of ProfileData | 0 |
| done | `ScottContinuous::ScottContinuous.comp` | subgoal of Scott continuity | 0 |
| done | `ScottOpen::ScottOpen.compl_finset_Iic` | subgoal of Scott topology | 0 |
| done | `ScottOpen::ScottOpen.eq_iUnion_wayBelow` | subgoal of Scott topology (untagged) | 0 |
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
| done | `TentParams::TentParams.K0_lt_K` | subgoal of TentParams | 0 |
| done | `TentParams::TentParams.K0_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| done | `TentParams::TentParams.K_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| done | `TentParams::TentParams.a1_pos` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| done | `TentParams::TentParams.a_lt_K0` | subgoal of log-tent parameters (Component 4) (untagged) | 0 |
| done | `TentParams::TentParams.a_lt_a1` | subgoal of TentParams | 0 |
| done | `WPlusReal::WPlusReal.WPlusReal_at_a1` | subgoal of WPlusReal (untagged) | 0 |
| done | `WPlusReal::WPlusReal.W_minus_w_mul` | subgoal of WPlusReal (untagged) | 0 |
| done | `WPlusReal::WPlusReal.antiderivOn` | subgoal of WPlusReal (untagged) | 0 |
| done | `WPlusReal::WPlusReal.antideriv_at_a1` | subgoal of WPlusReal (untagged) | 0 |
| done | `WPlusReal::WPlusReal.continuous` | subgoal of WPlusReal | 0 |
| done | `WPlusReal::WPlusReal.convex_upper` | subgoal of WPlusReal | 0 |
| done | `WPlusReal::WPlusReal.eq_of_mem_frontier_Iic` | subgoal of WPlusReal (untagged) | 0 |
| done | `WPlusReal::WPlusReal.eq_zero_of_le_a` | subgoal of WPlusReal (untagged) | 0 |
| done | `WPlusReal::WPlusReal.mul_log_div_le_sub` | subgoal of WPlusReal (untagged) | 0 |
| done | `WayBelow::WayBelow.le` | subgoal of way-below ≪ | 0 |
| done | `WayBelow::WayBelow.le_trans` | subgoal of way-below ≪ | 0 |
| done | `WayBelow::WayBelow.trans_le` | subgoal of way-below ≪ | 0 |
| done | `activeProfiles::activeProfiles.mem_iff` | subgoal of activeProfiles (untagged) | 0 |
| done | `activeProfiles::activeProfiles.upperClosure_props` | subgoal of activeProfiles | 0 |
| done | `anchor::anchor.cell_dom` | subgoal of anchor | 0 |
| done | `anchor::anchor.mem_scottOpen_imp_A_sub` | subgoal of anchor | 0 |
| done | `anchor::anchor.not_mem_scottOpen_imp_C_disjoint` | subgoal of anchor | 0 |
| done | `anchor::anchor.upper_dom` | subgoal of anchor | 0 |
| done | `anchor::cell_dom_aux` | subgoal of anchor (untagged) | 0 |
| done | `anchor::upper_dom_aux` | subgoal of anchor (untagged) | 0 |
| done | `anchorBound::anchorBound.apply` | subgoal of anchorBound | 0 |
| done | `anchorBound::anchorBound.apply_eq_sum_active` | subgoal of anchorBound | 0 |
| done | `anchorBound::anchorBound.le_capacity` | subgoal of anchorBound | 0 |
| done | `anchorCoeff::anchorCoeff.eq_zero_of_le_a` | subgoal of anchorCoeff | 0 |
| done | `anchorCoeff::anchorCoeff.nonneg` | subgoal of anchorCoeff | 0 |
| done | `approxOp::approxOp.apply` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.dirac_apply_nonneg` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.eq_ofReal_of_finite` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.eval_tendsto` | subgoal of tendsto_along_directed | 0 |
| done | `approxOp::approxOp.finset_sum_ofReal` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.ge_on_plateau` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.ge_sum_rawTerm` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.kappa_term_tendsto` | subgoal of tendsto_along_directed | 0 |
| done | `approxOp::approxOp.le_anchorBound` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.le_capacity` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.mono` | subgoal of mono | 0 |
| done | `approxOp::approxOp.mono_atom_add` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.mono_of_simple_wayBelow` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.mono_simple` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.mono_upward_move` | subgoal of approxOp | 0 |
| done | `approxOp::approxOp.rawTerm_apply_eq` | subgoal of tendsto_along_directed | 0 |
| done | `approxOp::approxOp.rawTerm_tendsto` | subgoal of tendsto_along_directed | 0 |
| done | `approxOp::approxOp.tendsto_along_directed` | subgoal of tendsto_along_directed | 0 |
| done | `approxOp::approxOp.tendsto_on_finset_sum` | subgoal of tendsto_along_directed | 0 |
| done | `approxOpReal::approxOpReal.indReal_ffx_le_hS` | subgoal of approxOpReal (untagged) | 0 |
| done | `approxOpReal::approxOpReal.indReal_le_of_le` | subgoal of approxOpReal (untagged) | 0 |
| done | `approxOpReal::approxOpReal.mono_upward_ssubset` | subgoal of approxOpReal | 0 |
| done | `approxOpReal::approxOpReal.mono_upward_ssubset_ST` | subgoal of approxOpReal | 0 |
| done | `approxOpReal::approxOpReal.mono_upward_ssubset_neutral` | subgoal of approxOpReal (untagged) | 0 |
| done | `approxOpReal::approxOpReal.mono_upward_ssubset_realSum` | subgoal of approxOpReal (untagged) | 0 |
| done | `approxOpReal::approxOpReal.moved_mass_nonneg` | subgoal of approxOpReal (untagged) | 0 |
| done | `approxOpReal::approxOpReal.realSum_eq` | subgoal of approxOpReal (untagged) | 0 |
| done | `atomAddUpdates::A_lt_top_of_univ_lt` | subgoal of atomAddUpdates (untagged) | 0 |
| done | `atomAddUpdates::atom_add_updates` | subgoal of Component 6 | 0 |
| done | `atomAddUpdates::cellVal_le_atom_add` | subgoal of atomAddUpdates (untagged) | 0 |
| done | `atomAddUpdates::diffVal_le_atom_add` | subgoal of atomAddUpdates (untagged) | 0 |
| done | `atomAddUpdates::profile_mass_le_atom_add` | subgoal of atomAddUpdates (untagged) | 0 |
| done | `cellC::openA.antitone` | subgoal of openA | 0 |
| done | `cellC::openA.preimage_insert_union` | subgoal of openA | 0 |
| done | `cellC::openA.preimage_inter_eq_B` | subgoal of openA | 0 |
| done | `cellC::openA.sdiff_B_eq_C` | subgoal of openA | 0 |
| done | `cellC::openA.subset_B_of_ssubset` | subgoal of openA | 0 |
| done | `cellPushReal::cellPushReal.bounds` | subgoal of cellPushReal | 0 |
| done | `cellPushReal::cellPushReal.le_mass_mul_ind` | subgoal of cellPushReal | 0 |
| done | `cellPushReal::cellPushReal.nonneg` | subgoal of cellPushReal | 0 |
| done | `cellPushReal::cellPushReal.pushforward_eq_ofReal` | subgoal of cellPushReal | 0 |
| done | `cellSelfTaperLe::cell_self_taper_le` | subgoal of Component 6 | 0 |
| done | `cellVal::anchor_dom` | subgoal of Component 3 | 0 |
| done | `cellVal::cellVal.le_A` | subgoal of cellVal | 0 |
| done | `cellVal::cellVal.univ` | subgoal of cellVal | 0 |
| done | `clamp::clamp.clamp_eq_of_ofReal_le` | subgoal of clamp (untagged) | 0 |
| done | `clamp::clamp.continuous` | subgoal of clamp | 0 |
| done | `clamp::clamp.le_of_le_ofReal` | subgoal of clamp | 0 |
| done | `clamp::clamp.min_ofReal_ne_top` | subgoal of clamp (untagged) | 0 |
| done | `clamp::clamp.mono` | subgoal of clamp | 0 |
| done | `clamp::clamp.nonneg` | subgoal of clamp (untagged) | 0 |
| done | `clamp::clamp.ofReal` | subgoal of clamp | 0 |
| done | `clamp::clamp.ofReal_le` | subgoal of clamp | 0 |
| done | `coeffMax::coeffMax.anchorCoeff_le` | subgoal of coeffMax | 0 |
| done | `component3PushforwardSum::component3_pushforward_sum` | subgoal of Component 3 | 0 |
| done | `component3Telescoping::component3_telescoping` | subgoal of Component 3 | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.castAdd_ne_natAdd` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.edge_index_eq` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.edge_lt_final` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.edge_val` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.eq_simpleSum` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.ite_lt_succ_eq` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.left_remaining_ge` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.simpleSum_add_coord` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.simpleSum_apply` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.simpleSum_isSimple` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.simpleSum_move_coord` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.simpleSum_weightAfter_final` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.simpleSum_weightAfter_zero` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.sum_ite_edge_succ` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.sum_ite_edge_succ_right` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.weightAfter_final_left` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.weightAfter_final_right` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.weightAfter_succ_atom` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6ElementaryTransport.weightAfter_succ_edge` | subgoal of Component 6.1c | 0 |
| done | `component6ElementaryTransport::component6_elementary_transport` | subgoal of Component 6.1c | 0 |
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
| done | `eta::eta.nonneg` | subgoal of eta | 0 |
| done | `eta::eta.one_sub_pos` | subgoal of eta | 0 |
| done | `eta::eta.one_sub_sq_pos` | subgoal of eta | 0 |
| done | `eta::eta.pos_of_nonempty` | subgoal of eta | 0 |
| done | `finsetExistsMinimalSubset::finset_exists_minimal_subset` | subgoal of Component 3 | 0 |
| done | `gridMesh::gridMesh.pos` | subgoal of Component 5.4 | 0 |
| done | `gridVal::gridVal.apply_eq_sum_Jplus` | subgoal of Component 5.4b | 0 |
| done | `indReal::indReal.dirac_apply_eq` | subgoal of indReal | 0 |
| done | `indReal::indReal.nonneg` | subgoal of indReal (untagged) | 0 |
| done | `kappa::kappa.eq_zero_of_le_a` | subgoal of kappa | 0 |
| done | `kappa::kappa.le_cap` | subgoal of kappa | 0 |
| done | `kappa::kappa.le_linear` | subgoal of kappa | 0 |
| done | `kappa::kappa.nonneg` | subgoal of kappa | 0 |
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
| done | `psiBuf::TentParams.zero_le_a_vanishes` | subgoal of TentParams | 0 |
| done | `psiBuf::psiBuf.bound` | subgoal of psiBuf | 0 |
| done | `psiBuf::psiBuf.continuous` | subgoal of psiBuf | 0 |
| done | `psiBuf::psiBuf.mono` | subgoal of psiBuf | 0 |
| done | `psiBuf::psiBuf.self_taper_comp` | subgoal of psiBuf | 0 |
| done | `psiReal::psiReal.continuous` | subgoal of psiReal | 0 |
| done | `psiReal::psiReal.eq_cap_of_K_le` | subgoal of psiReal (untagged) | 0 |
| done | `psiReal::psiReal.eq_of_Icc` | subgoal of psiReal (untagged) | 0 |
| done | `psiReal::psiReal.eq_zero_of_le_K0` | subgoal of psiReal (untagged) | 0 |
| done | `psiReal::psiReal.le_b_mul` | subgoal of psiReal (untagged) | 0 |
| done | `psiReal::psiReal.le_cap` | subgoal of psiReal (untagged) | 0 |
| done | `psiReal::psiReal.mono` | subgoal of psiReal (untagged) | 0 |
| done | `psiReal::psiReal.nonneg` | subgoal of psiReal (untagged) | 0 |
| done | `psiReal::psiReal.self_taper` | subgoal of psiReal | 0 |
| done | `pushforward::pushforward.add` | subgoal of pushforward g_*μ (untagged) | 0 |
| done | `pushforward::pushforward.apply_eq_of_forall_eq` | subgoal of pushforward g_*μ (untagged) | 0 |
| done | `pushforward::pushforward.le_apply_of_forall_le` | subgoal of pushforward g_*μ (untagged) | 0 |
| done | `pushforward::pushforward.scott` | subgoal of pushforward | 0 |
| done | `rawCoeff::rawCoeff.eq_zero_of_le_a` | subgoal of rawCoeff | 0 |
| done | `rawCoeff::rawCoeff.le_beta` | subgoal of rawCoeff | 0 |
| done | `rawCoeff::rawCoeff.le_cap` | subgoal of rawCoeff | 0 |
| done | `rawCoeff::rawCoeff.nonneg` | subgoal of rawCoeff | 0 |
| done | `rawTerm::rawTerm.apply_of_lt_K` | subgoal of rawTerm | 0 |
| done | `rawTerm::rawTerm.le_anchor` | subgoal of rawTerm | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.demand_mono` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.hall_after_slack_push` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.hall_of_majorization` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.hall_of_tight_left` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.hall_of_tight_right` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.mem_neighbor_of_le` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.neighbor_mono` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.splitting_lemma_simple` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.splitting_transport_step` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.transportSupport_exhaust_lt` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.transportSupport_tight_lt` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.transport_of_blocks` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.transport_of_hall` | subgoal of Component 6.1b | 0 |
| done | `splittingLemmaSimple::splittingLemmaSimple.transport_of_hall_from_hall` | subgoal of Component 6.1b | 0 |
| done | `sqFamily::sqFamily.batch_reaching_list` | subgoal of Component 1.3a | 0 |
| done | `sqFamily::sqFamily.directed` | subgoal of Component 1 | 0 |
| done | `sqFamily::sqFamily.dominated_pair` | subgoal of Component 1 | 0 |
| done | `sqFamily::sqFamily.fs` | subgoal of Component 1 | 0 |
| done | `sqFamily::sqFamily.isLUB` | subgoal of Component 1 | 0 |
| done | `sqFamily::sqFamily.nonempty` | subgoal of square family {h²} (untagged) | 0 |
| done | `telescopingInter::telescoping_inter` | subgoal of Component 3 | 0 |
| done | `upperEraseMinimalProps::upper_erase_minimal_props` | subgoal of Component 3 | 0 |
| done | `upperPreimageScottOpen::upper_preimage_scottOpen` | subgoal of Component 3 | 0 |
| done | `upwardMoveUpdates::A_lt_top_of_univ_lt` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::A_sub_A_of_subset` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_add_cancel_sandwich` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_add_le_of_le_sub` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_add_right_tsub` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_add_tsub_eq_tsub_add` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_dirac_mass_sub_cancel` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_sub_cancel_sandwich` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_tsub_cancel_add_right` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_tsub_eq_tsub_add_tsub` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_tsub_rearrange_add` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::ENNReal_tsub_unpack` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::cellPushReal_eq_of_diffVal_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::cellVal_le_upward_k_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::diffVal_eq_upward_at_S` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::diffVal_eq_upward_at_T` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::diffVal_eq_upward_neutral` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::diffVal_le_upward_k_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::dirac_eq_on_profile_A` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::dirac_x_le_dirac_y_on_A` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::hT_mem_U_of_ffy_mem_U` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::interBI_subset_interAI` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::le_mass_of_move_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_AI_of_mem_AI` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_A_neutral_dirac_balance` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_A_x_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_A_y_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_A_y_of_mem_A_x` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_B_x_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_B_y_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_inter_carrier_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_profile_A_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::mem_profile_B_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::not_mem_inter_of_not_mem_left` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::profile_mass_add_T` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::profile_mass_antitone` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::profile_mass_eq_of_k_eq` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::profile_mass_le_move` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::profile_mass_move` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::upward_cellPush_S` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::upward_cellPush_T` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::upward_cellPush_neutral` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::upward_move_updates_eq` | subgoal of Component 6 | 0 |
| done | `upwardMoveUpdates::upward_move_updates_ssubset` | subgoal of Component 6 | 0 |
| done | `upwardMoveUpdates::x_not_mem_B_S` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::y_mem_B_S` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::y_mem_preimage_iff` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `upwardMoveUpdates::μ'_profile_lt_of_μ_lt` | subgoal of upwardMoveUpdates (untagged) | 0 |
| done | `wPlus::wPlus.continuous` | subgoal of wPlus | 0 |
| done | `wPlus::wPlus.eq_one_on_plateau` | subgoal of wPlus | 0 |
| done | `wPlus::wPlus.le_one` | subgoal of wPlus (untagged) | 0 |
| done | `wPlus::wPlus.nonneg` | subgoal of wPlus (untagged) | 0 |
| done | `wPlusReal::wPlusReal.b_mul_log_a1_a` | subgoal of wPlusReal (untagged) | 0 |
| done | `wPlusReal::wPlusReal.continuous` | subgoal of wPlusReal | 0 |
| done | `wPlusReal::wPlusReal.eq_log_of_mem_Ioo` | subgoal of wPlusReal (untagged) | 0 |
| done | `wPlusReal::wPlusReal.eq_of_mem_frontier_Iic` | subgoal of wPlusReal (untagged) | 0 |
| done | `wPlusReal::wPlusReal.eq_one_of_ge_a1` | subgoal of wPlusReal (untagged) | 0 |
| done | `wPlusReal::wPlusReal.eq_one_of_gt_a1` | subgoal of wPlusReal (untagged) | 0 |
| done | `wPlusReal::wPlusReal.eq_zero_of_le_a` | subgoal of wPlusReal (untagged) | 0 |
| done | `wPlusReal::wPlusReal.le_one` | subgoal of wPlusReal (untagged) | 0 |
| done | `wPlusReal::wPlusReal.min_a1` | subgoal of wPlusReal (untagged) | 0 |
| done | `wPlusReal::wPlusReal.mono` | subgoal of wPlusReal | 0 |
| done | `wPlusReal::wPlusReal.nonneg` | subgoal of wPlusReal (untagged) | 0 |
| done | `wTent::wTent.clamp_eq_toReal_of_le_ofReal_K0` | subgoal of wTent (untagged) | 0 |
| done | `wTent::wTent.continuous` | subgoal of wTent | 0 |
| done | `wTent::wTent.eq_one_on_plateau` | subgoal of wTent (untagged) | 0 |
| done | `wTent::wTent.eq_zero_of_ofReal_K_le` | subgoal of wTent | 0 |
| done | `wTent::wTent.le_one` | subgoal of wTent (untagged) | 0 |
| done | `wTent::wTent.nonneg` | subgoal of wTent (untagged) | 0 |
| done | `wTentReal::wTentReal.a1_le_K0` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.antitone_on_Ici_K0` | subgoal of wTentReal | 0 |
| done | `wTentReal::wTentReal.b_mul_log_K_K0` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.continuous` | subgoal of wTentReal | 0 |
| done | `wTentReal::wTentReal.eq_log_on_Icc` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.eq_of_mem_frontier_Iic` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.eq_one_of_mem_plateau` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.eq_wPlus_of_le_K0` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.eq_zero_of_K_le` | subgoal of wTentReal | 0 |
| done | `wTentReal::wTentReal.eq_zero_of_le_a` | subgoal of wTentReal | 0 |
| done | `wTentReal::wTentReal.le_one` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.le_wPlus` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.mono_on_Iic_K0` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.nonneg` | subgoal of wTentReal (untagged) | 0 |
| done | `wTentReal::wTentReal.wPlusReal_eq_one_of_ge_a1` | subgoal of wTentReal (untagged) | 0 |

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
| done | `cellVal` |  | 0 |  |
| done | `diffVal` |  | 0 |  |
| done | `dirac` | Dirac δ_x | 0 |  |
| done | `openDiff` | crescent mass δ_μ (Jones §5.1) | 0 |  |
| done | `pushforward` | pushforward g_*μ | 0 |  |

### Profile–anchor decomposition

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `ProfileData` | profile–anchor data (Component 2) | 0 |  |
| done | `anchor` |  | 0 |  |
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
| done | `FPlus` |  | 0 |  |
| done | `FPlusReal` |  | 0 |  |
| done | `TentParams` | log-tent parameters (Component 4) | 0 |  |
| done | `WPlusReal` |  | 0 |  |
| done | `clamp` |  | 0 |  |
| done | `psiBuf` |  | 0 |  |
| done | `psiReal` |  | 0 |  |
| done | `wPlus` |  | 0 |  |
| done | `wPlusReal` |  | 0 |  |
| done | `wTent` |  | 0 |  |
| done | `wTentReal` |  | 0 |  |

### Approximating operator Q

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `activeProfiles` |  | 0 |  |
| done | `anchorBound` |  | 0 |  |
| done | `anchorCoeff` |  | 0 |  |
| done | `approxOp` | approximating operator Q (Component 5) | 0 |  |
| done | `approxOpReal` |  | 0 |  |
| done | `cellPushReal` |  | 0 |  |
| done | `coeffMax` |  | 0 |  |
| done | `eta` |  | 0 |  |
| done | `gridMesh` |  | 0 |  |
| done | `gridVal` |  | 0 |  |
| done | `indReal` |  | 0 |  |
| done | `kappa` |  | 0 |  |
| done | `rawCoeff` |  | 0 |  |
| done | `rawTerm` |  | 0 |  |
| done | `sqFamily` | square family {h²} | 0 |  |

### Proof components 1–7

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Component1` | Component 1: square saturation | 0 |  |
| done | `Component2` | Component 2: profiles | 0 |  |
| done | `Component3` | Component 3: cell valuations | 0 |  |
| done | `Component5` | Component 5: capacity & separation | 0 |  |
| done | `Component6` | Component 6: Scott continuity of Q | 0 |  |
| done | `Component7` | Component 7: batch reaching | 0 |  |

### Main theorems

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Main` | Main theorems (V, V_≤1, V_1) | 0 |  |

### Auxiliary

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Misc` |  | 0 |  |

