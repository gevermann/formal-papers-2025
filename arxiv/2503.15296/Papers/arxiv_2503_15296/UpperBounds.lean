module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Tian Li, Po-Wen Yang, "Constructing the
   antimagic labelings for double stars union paths on three vertices", arXiv:2503.15296 (v1),
   https://arxiv.org/abs/2503.15296v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15296.DoubleStarPartition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General and Double-Star Upper Bounds for $\tau(G)$ and $\tau(S_{a,b})$

Upper bounds under standard Lean axioms on the number $c$ of three-vertex path copies such that
$G + c P_3$ is antimagic, together with exact double-star invariants, numerical evaluations of
$\tau_0(m)$, and improved linear bounds for $S_{a,b} + c P_3$, formalizing Section 1 (Theorem 1,
Equations (1)–(2), and Table 1) and Section 2 (Lemmas 3 and 4) of Wei-Tian Li and Po-Wen Yang,
*Constructing the antimagic labelings for double stars union paths on three vertices*
(`arXiv:2503.15296v1`).

## Main declarations

- **General Chaves et al. bounds and isolated-vertex counterexample**:
  `c_le_linear_bound_of_isAntimagic`, `tau_le_linear_bound`,
  `c_le_quadratic_bound_of_isAntimagic`, `c_le_beta_of_isAntimagic`, `tau_le_beta`,
  `isolatedDoubleStarCounterexample`, `isAntimagic_isolatedDoubleStarCounterexample`,
  `zero_le_tau_isolatedDoubleStarCounterexample`, `beta_isolatedDoubleStarCounterexample`,
  `not_tau_le_beta_isolatedDoubleStarCounterexample`, `exists_counterexample_tau_le_beta`.
- **Double-star invariants, quadratic-linear regime comparison, and $\tau_0(m)$ values**:
  `doubleStar_no_isolated`, `isEmpty_doubleStar_component_iso_pathGraph_two`,
  `isEmpty_doubleStar_iso_pathGraph_two`, `internalEdgeCount_doubleStar`,
  `threePathComponentCount_doubleStar`, `beta_doubleStar`, `tauZero_mono`,
  `tauLinear_six_le_tauZero`, `tauZero_le_tauLinear_five`, `beta_doubleStar_of_ge_twentySix`,
  `tau_doubleStar_le_of_ge_twentySix`, `beta_doubleStar_of_le_twentyFive`,
  `tau_doubleStar_le_of_le_twentyFive`, `c_real_le_of_isAntimagic_doubleStar`,
  `c_le_tauZero_of_isAntimagic_doubleStar`, `le_real_bound_of_le_tau_doubleStar`,
  `tauZero_three` .. `tauZero_twentySix`, `nonneg_doubleStarTauFormula`,
  `doubleStarTauFormula_lt_beta_of_le_two`, `doubleStarTauFormula_balanced_eq_beta`.
- **Improved double-star upper bounds**:
  `c_le_two_mul_add_one_of_isAntimagic_doubleStar_one`,
  `c_le_two_mul_add_sub_one_of_two_le_doubleStar`,
  `c_le_two_mul_add_sub_one_of_isAntimagic_doubleStar`,
  `c_le_two_mul_add_five_of_isAntimagic_doubleStar_seven`,
  `c_le_doubleStarTauFormula_of_isAntimagic`, `tau_doubleStar_le_doubleStarTauFormula`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 129–280`): Theorem 1, Equations (1)–(2), and Table 1.
- Section 2 (`lines 356–474`): Lemma 3 and Lemma 4.

## Formalization Notes

Theorem 1 (`\label{theorem}`, `main.tex:137–139`) states $\tau(G) \le \beta(G)$ for an arbitrary
graph $G$ without excluding isolated vertices (unlike Chaves et al., Corollary 2). Adding a single
isolated vertex to $S_{1,2}$ (`isolatedDoubleStarCounterexample`, $n = 6$, $m = 4$) gives an
antimagic graph ($\tau(G) \ge 0$) with $\beta(G) = -1$; `tau_le_beta` proves the sharp statement
for all finite graphs without isolated vertices, while `tau_le_linear_bound` holds unconditionally.
-/

public section

namespace Papers.arxiv_2503_15296

/-! ### 1. Combinatorial Label-Sum Bounds -/

private lemma two_mul_sum_ge_of_gt {W : Finset ℕ} (M : ℕ) (hgt : ∀ x ∈ W, M < x) :
    W.card * (2 * M + W.card + 1) ≤ 2 * ∑ x ∈ W, x := by
  let e := W.orderEmbOfFin rfl
  have hsum : ∑ x ∈ W, x = ∑ idx : Fin W.card, e idx := by
    refine (Finset.sum_bij (fun idx _ ↦ e idx)
      (fun idx _ ↦ Finset.orderEmbOfFin_mem W rfl idx) (fun _ _ _ _ h ↦ e.injective h)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)).symm
    obtain ⟨idx, rfl⟩ : x ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
    exact ⟨idx, Finset.mem_univ idx, rfl⟩
  have hstep : ∀ idx : Fin W.card, M + 1 + idx.val ≤ e idx := by
    intro ⟨k, hk⟩; change M + 1 + k ≤ e ⟨k, hk⟩
    induction k with
    | zero => have := hgt (e ⟨0, hk⟩) (Finset.orderEmbOfFin_mem W rfl ⟨0, hk⟩); omega
    | succ k ih =>
      have hk' : k < W.card := by omega
      have := ih hk'
      have : e ⟨k, hk'⟩ < e ⟨k + 1, hk⟩ := e.strictMono (Fin.lt_def.mpr (by simp))
      omega
  have harith : ∀ n : ℕ, 2 * ∑ idx : Fin n, (M + 1 + idx.val) = n * (2 * M + n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      rw [Fin.sum_univ_castSucc, Nat.mul_add]
      simp only [Fin.val_castSucc, Fin.val_last, ihn]; ring
  have hle : ∑ idx : Fin W.card, (M + 1 + idx.val) ≤ ∑ idx : Fin W.card, e idx :=
    Finset.sum_le_sum fun idx _ ↦ hstep idx
  rw [hsum, ← harith W.card]; omega

private lemma two_mul_sum_le_of_subset_Icc {L : Finset ℕ} {M : ℕ} (hsub : L ⊆ Finset.Icc 1 M) :
    2 * ∑ x ∈ L, x ≤ L.card * (2 * M - L.card + 1) := by
  have hk_le : L.card ≤ M := by
    have := Finset.card_le_card hsub
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  let R := Finset.Icc 1 M \ L
  have hR_card : R.card = M - L.card := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.add_sub_cancel]
  have hR_lb : R.card * (2 * 0 + R.card + 1) ≤ 2 * ∑ x ∈ R, x :=
    two_mul_sum_ge_of_gt 0 fun x hx ↦ (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1
  have htot : 2 * ∑ x ∈ L, x + 2 * ∑ x ∈ R, x = M * (M + 1) := by
    rw [← Nat.mul_add, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hsub, sum_Icc_one_eq M]
    obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self M).two_dvd
    rw [hq]; omega
  rw [hR_card, Nat.mul_zero, zero_add] at hR_lb
  set sumL : ℕ := ∑ x ∈ L, x
  set sumR : ℕ := ∑ x ∈ R, x
  have hz_tot : 2 * (sumL : ℤ) + 2 * (sumR : ℤ) = (M : ℤ) * ((M : ℤ) + 1) := by
    exact_mod_cast htot
  have hz_R : ((M : ℤ) - (L.card : ℤ)) * ((M : ℤ) - (L.card : ℤ) + 1) ≤ 2 * (sumR : ℤ) := by
    have h1 : (((M - L.card) * (M - L.card + 1) : ℕ) : ℤ) ≤ ((2 * sumR : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hR_lb
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.ofNat_sub hk_le, Nat.cast_mul,
      Nat.cast_ofNat] at h1
    exact h1
  have hz_goal : 2 * (sumL : ℤ) ≤ (L.card : ℤ) * (2 * (M : ℤ) - (L.card : ℤ) + 1) := by
    nlinarith
  have hk_2M : L.card ≤ 2 * M := by omega
  have hcast : (((L.card * (2 * M - L.card + 1)) : ℕ) : ℤ) =
      (L.card : ℤ) * (2 * (M : ℤ) - (L.card : ℤ) + 1) := by
    push_cast [Int.ofNat_sub hk_2M]; ring
  exact Int.ofNat_le.mp (by rw [hcast]; exact_mod_cast hz_goal)

private lemma tau_le_of_isAntimagic_bound {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet]
    {B : ℤ} (hub : ∀ c : ℕ, (unionThreePaths G c).IsAntimagic → (c : ℤ) ≤ B) :
    tau G ≤ (B : WithBot ℤ) := by
  by_cases hG : G.IsAntimagic
  · classical
    let S : Set ℕ := {k : ℕ | ∀ c' ≤ k, (unionThreePaths G c').IsAntimagic}
    have hbdd : BddAbove S := (bddAbove_antimagic_unionThreePaths G).mono fun _ hc ↦ hc _ le_rfl
    have h0 : (0 : ℕ) ∈ S := fun c' hc' ↦ by
      obtain rfl : c' = 0 := by omega
      exact (unionThreePathsZeroIso G).isAntimagic_iff.mpr hG
    have hsSup : sSup S ∈ S := Nat.sSup_mem ⟨0, h0⟩ hbdd
    rw [tau_def, ite_eq_left_iff.mpr fun h ↦ absurd hG h]
    change (((sSup S : ℕ) : ℤ) : WithBot ℤ) ≤ (B : WithBot ℤ)
    exact WithBot.coe_le_coe.mpr (hub (sSup S) (hsSup (sSup S) le_rfl))
  · rw [tau_eq_bot_iff.mpr hG]; exact bot_le

/-! ### 2. General Chaves et al. Bounds (Theorem 1) -/

private lemma isLeaf_unionThreePaths_inl_iff {V : Type*} (G : SimpleGraph V) (c : ℕ) (v : V) :
    (unionThreePaths G c).IsLeaf (.inl v) ↔ G.IsLeaf v := by
  refine ⟨fun ⟨z, hadj, huniq⟩ ↦ ?_, fun ⟨w, hadj, huniq⟩ ↦ ?_⟩
  · rcases z with w | _
    · change (unionThreePaths G c).Adj (.inl v) (.inl w) at hadj
      rw [unionThreePaths_def, SimpleGraph.sum_adj_inl] at hadj
      refine ⟨w, hadj, fun u hu ↦ Sum.inl.inj (huniq (.inl u) ?_)⟩
      change (unionThreePaths G c).Adj (.inl v) (.inl u)
      rwa [unionThreePaths_def, SimpleGraph.sum_adj_inl]
    · change (unionThreePaths G c).Adj (.inl v) _ at hadj
      rw [unionThreePaths_def] at hadj; simp at hadj
  · change G.Adj v w at hadj
    refine ⟨.inl w, ?_, ?_⟩
    · change (unionThreePaths G c).Adj (.inl v) (.inl w)
      rwa [unionThreePaths_def, SimpleGraph.sum_adj_inl]
    · rintro (u | _) hu
      · change (unionThreePaths G c).Adj (.inl v) (.inl u) at hu
        rw [unionThreePaths_def, SimpleGraph.sum_adj_inl] at hu
        exact congrArg Sum.inl (huniq u hu)
      · change (unionThreePaths G c).Adj (.inl v) _ at hu
        rw [unionThreePaths_def] at hu; simp at hu

private lemma pathGraph_three_adj_zero_one' : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
private lemma pathGraph_three_adj_one_two' : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide

private lemma mem_supp_of_adj {V : Type*} {G : SimpleGraph V} {K : G.ConnectedComponent}
    {u v : V} (hu : u ∈ K.supp) (hadj : G.Adj u v) : v ∈ K.supp := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
  exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans hu

private def threePathCompEdge {V : Type*} {G : SimpleGraph V} {K : G.ConnectedComponent}
    (φ : SimpleGraph.pathGraph 3 ≃g G.induce K.supp) (j : Fin 2) : G.edgeSet :=
  if j.val = 0 then
    ⟨s((φ 0).1, (φ 1).1), G.mem_edgeSet.mpr (φ.map_rel_iff.mpr pathGraph_three_adj_zero_one')⟩
  else
    ⟨s((φ 1).1, (φ 2).1), G.mem_edgeSet.mpr (φ.map_rel_iff.mpr pathGraph_three_adj_one_two')⟩

private lemma not_isLeaf_threePathComp_center {V : Type*} {G : SimpleGraph V}
    {K : G.ConnectedComponent} (φ : SimpleGraph.pathGraph 3 ≃g G.induce K.supp) :
    ¬ G.IsLeaf (φ 1).1 := by
  intro hl
  have h01 : G.Adj (φ 1).1 (φ 0).1 :=
    (φ.map_rel_iff.mpr pathGraph_three_adj_zero_one').symm
  have h12 : G.Adj (φ 1).1 (φ 2).1 :=
    φ.map_rel_iff.mpr pathGraph_three_adj_one_two'
  have heq : φ 0 = φ 2 := Subtype.ext (hl.eq_of_adj h01 h12)
  have h02 := φ.injective heq
  simp at h02

private lemma inducedWeight_threePathComp_center {V : Type*} (G : SimpleGraph V)
    [Finite G.edgeSet] (c : ℕ) {K : G.ConnectedComponent}
    (φ : SimpleGraph.pathGraph 3 ≃g G.induce K.supp)
    (f : (unionThreePaths G c).EdgeLabeling ℕ) :
    (unionThreePaths G c).inducedWeight f (.inl (φ 1).1) =
      f ((unionThreePathsEdgeEquiv G c).symm (.inl (threePathCompEdge φ 0))) +
      f ((unionThreePathsEdgeEquiv G c).symm (.inl (threePathCompEdge φ 1))) := by
  classical
  rw [SimpleGraph.inducedWeight_def]
  let e0 : (unionThreePaths G c).edgeSet :=
    (unionThreePathsEdgeEquiv G c).symm (.inl (threePathCompEdge φ 0))
  let e1 : (unionThreePaths G c).edgeSet :=
    (unionThreePathsEdgeEquiv G c).symm (.inl (threePathCompEdge φ 1))
  have he01 : e0 ≠ e1 := fun h ↦ by
    have h' : threePathCompEdge φ 0 = threePathCompEdge φ 1 :=
      Sum.inl.inj ((unionThreePathsEdgeEquiv G c).symm.injective h)
    have hmem : (φ 0).1 ∈ (threePathCompEdge φ 1).1 := by
      rw [← h']; exact Sym2.mem_mk_left _ _
    dsimp [threePathCompEdge] at hmem
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · have := φ.injective (Subtype.ext h1); simp at this
    · have := φ.injective (Subtype.ext h2); simp at this
  have hset : (Set.toFinite {e : (unionThreePaths G c).edgeSet |
      e.1 ∈ (unionThreePaths G c).incidenceSet (.inl (φ 1).1)}).toFinset = {e0, e1} := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun he ↦ ?_, ?_⟩
    · obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp he.2
      have hadj : (unionThreePaths G c).Adj (.inl (φ 1).1) z :=
        (unionThreePaths G c).mem_edgeSet.mp (hz ▸ e.2)
      rcases z with w | _
      · rw [unionThreePaths_def, SimpleGraph.sum_adj_inl] at hadj
        have hw : w ∈ K.supp := mem_supp_of_adj (φ 1).2 hadj
        have hadj_ind : (G.induce K.supp).Adj (φ 1) ⟨w, hw⟩ := hadj
        obtain ⟨u, hφu⟩ : ∃ u : Fin 3, φ u = ⟨w, hw⟩ :=
          ⟨φ.symm ⟨w, hw⟩, φ.apply_symm_apply ⟨w, hw⟩⟩
        have hu_adj : (SimpleGraph.pathGraph 3).Adj 1 u := by
          rw [← φ.map_rel_iff, hφu]; exact hadj_ind
        have hu02 : u = 0 ∨ u = 2 := by fin_cases u <;> simp_all [SimpleGraph.pathGraph_adj]
        have hw_eq : (φ u).1 = w := congrArg Subtype.val hφu
        rcases hu02 with rfl | rfl
        · left; apply Subtype.ext
          rw [hz, ← hw_eq]; dsimp [e0, threePathCompEdge]
          rw [coe_unionThreePathsEdgeEquiv_symm_inl, Sym2.map_mk]
          exact Sym2.eq_swap
        · right; apply Subtype.ext
          rw [hz, ← hw_eq]; dsimp [e1, threePathCompEdge]
          rw [coe_unionThreePathsEdgeEquiv_symm_inl, Sym2.map_mk]
      · simp [unionThreePaths_def] at hadj
    · rintro (rfl | rfl)
      · refine ⟨e0.2, ?_⟩
        dsimp [e0, threePathCompEdge]
        rw [coe_unionThreePathsEdgeEquiv_symm_inl, Sym2.map_mk]
        exact Sym2.mem_mk_right _ _
      · refine ⟨e1.2, ?_⟩
        dsimp [e1, threePathCompEdge]
        rw [coe_unionThreePathsEdgeEquiv_symm_inl, Sym2.map_mk]
        exact Sym2.mem_mk_left _ _
  rw [hset, Finset.sum_pair (f := (f : (unionThreePaths G c).edgeSet → ℕ)) he01]

/-- **Unconditional linear upper bound on $P_3$ copies**: for every finite-edge graph `G`, if
`unionThreePaths G c` is antimagic, then
`c ≤ 2 * G.edgeSet.ncard + 5 * (internalEdgeCount G - threePathComponentCount G) + 1`. -/
theorem c_le_linear_bound_of_isAntimagic {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet]
    {c : ℕ} (h : (unionThreePaths G c).IsAntimagic) :
    (c : ℤ) ≤ 2 * (G.edgeSet.ncard : ℤ) +
      5 * ((internalEdgeCount G : ℤ) - (threePathComponentCount G : ℤ)) + 1 := by
  classical
  obtain ⟨f, hf_bij, hf_inj⟩ := SimpleGraph.isAntimagic_iff.mp h
  let m := G.edgeSet.ncard
  let M := m + 2 * c
  have hM : (unionThreePaths G c).edgeSet.ncard = M := ncard_edgeSet_unionThreePaths G c
  let TSet : Set G.ConnectedComponent :=
    {K : G.ConnectedComponent | Nonempty (G.induce K.supp ≃g SimpleGraph.pathGraph 3)}
  let φK : ∀ K : TSet, SimpleGraph.pathGraph 3 ≃g G.induce K.1.supp :=
    fun K ↦ K.2.some.symm
  have hT_fin : Finite TSet := by
    refine Finite.of_injective (fun K : TSet ↦ threePathCompEdge (φK K) 0) fun K₁ K₂ heq ↦ ?_
    dsimp only at heq
    have hmem : (φK K₁ 0).1 ∈ (threePathCompEdge (φK K₂) 0).1 := by
      rw [← heq]; exact Sym2.mem_mk_left _ _
    dsimp [threePathCompEdge] at hmem
    have hsupp : (φK K₁ 0).1 ∈ K₂.1.supp := by
      rcases Sym2.mem_iff.mp hmem with h0 | h1 <;> [rw [h0]; rw [h1]] <;> exact Subtype.prop _
    have hK1 := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (φK K₁ 0).2
    have hK2 := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hsupp
    exact Subtype.ext (hK1.symm.trans hK2)
  let _ : Fintype TSet := Fintype.ofFinite TSet
  have ht_card : Fintype.card TSet = threePathComponentCount G := by
    rw [threePathComponentCount_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let Idx := TSet ⊕ Fin c
  let ctrVert : Idx → V ⊕ (Σ _ : Fin c, Fin 3)
    | .inl K => .inl (φK K 1).1
    | .inr i => .inr ⟨i, 1⟩
  have hctr_inj : Function.Injective ctrVert := by
    rintro (K₁ | i₁) (K₂ | i₂) heq
    · have hv : (φK K₁ 1).1 = (φK K₂ 1).1 := Sum.inl.inj heq
      have hK1 := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (φK K₁ 1).2
      have hK2 := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (φK K₂ 1).2
      rw [hv] at hK1
      exact congrArg Sum.inl (Subtype.ext (hK1.symm.trans hK2))
    · simp [ctrVert] at heq
    · simp [ctrVert] at heq
    · exact congrArg Sum.inr (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1
  have hctr_not_leaf : ∀ x : Idx, ¬ (unionThreePaths G c).IsLeaf (ctrVert x)
    | .inl K => fun hl ↦ not_isLeaf_threePathComp_center (φK K)
        ((isLeaf_unionThreePaths_inl_iff G c _).mp hl)
    | .inr i => not_isLeaf_unionThreePaths_inr_one G c i
  let ctrEdge : Idx × Fin 2 → (unionThreePaths G c).edgeSet
    | (.inl K, j) => (unionThreePathsEdgeEquiv G c).symm (.inl (threePathCompEdge (φK K) j))
    | (.inr i, j) => unionThreePathsRightEdge G c i j
  have hctrEdge_inj : Function.Injective ctrEdge := by
    rintro ⟨K₁ | i₁, j₁⟩ ⟨K₂ | i₂, j₂⟩ heq
    · have heG : threePathCompEdge (φK K₁) j₁ = threePathCompEdge (φK K₂) j₂ :=
        Sum.inl.inj ((unionThreePathsEdgeEquiv G c).symm.injective heq)
      have hm1 : (φK K₁ 1).1 ∈ (threePathCompEdge (φK K₁) j₁).1 := by
        fin_cases j₁ <;> simp [threePathCompEdge]
      rw [heG] at hm1
      have hsupp : (φK K₁ 1).1 ∈ K₂.1.supp := by
        fin_cases j₂ <;> dsimp [threePathCompEdge] at hm1 <;>
          (rcases Sym2.mem_iff.mp hm1 with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
            exact Subtype.prop _)
      have hK_eq : K₁ = K₂ := Subtype.ext
        (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (φK K₁ 1).2).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hsupp))
      subst hK_eq
      refine Prod.ext rfl ?_
      by_contra hj
      have hj01 : (j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 1 ∧ j₂ = 0) := by
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all
      rcases hj01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm0 : (φK K₁ 0).1 ∈ (threePathCompEdge (φK K₁) 1).1 := by
          rw [← heG]; exact Sym2.mem_mk_left _ _
        dsimp [threePathCompEdge] at hm0
        rcases Sym2.mem_iff.mp hm0 with h1 | h2 <;>
          (have := (φK K₁).injective (Subtype.ext ‹_›); simp at this)
      · have hm0 : (φK K₁ 0).1 ∈ (threePathCompEdge (φK K₁) 1).1 := by
          rw [heG]; exact Sym2.mem_mk_left _ _
        dsimp [threePathCompEdge] at hm0
        rcases Sym2.mem_iff.mp hm0 with h1 | h2 <;>
          (have := (φK K₁).injective (Subtype.ext ‹_›); simp at this)
    · dsimp only [ctrEdge] at heq
      rw [unionThreePathsRightEdge_def] at heq
      have := (unionThreePathsEdgeEquiv G c).symm.injective heq; simp at this
    · dsimp only [ctrEdge] at heq
      rw [unionThreePathsRightEdge_def] at heq
      have := (unionThreePathsEdgeEquiv G c).symm.injective heq; simp at this
    · dsimp only [ctrEdge] at heq
      rw [unionThreePathsRightEdge_def, unionThreePathsRightEdge_def,
        ← disjointCopiesThreePathsEdgeEquiv_apply c (i₁, j₁),
        ← disjointCopiesThreePathsEdgeEquiv_apply c (i₂, j₂)] at heq
      have hp := (disjointCopiesThreePathsEdgeEquiv c).injective
        (Sum.inr.inj ((unionThreePathsEdgeEquiv G c).symm.injective heq))
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl
  let w : Idx → ℕ := fun x ↦ (unionThreePaths G c).inducedWeight f (ctrVert x)
  have hw_inj : Function.Injective w := hf_inj.comp hctr_inj
  have hw_sum : ∀ x : Idx, w x = f (ctrEdge (x, 0)) + f (ctrEdge (x, 1))
    | .inl K => inducedWeight_threePathComp_center G c (φK K) f
    | .inr i => inducedWeight_unionThreePaths_inr_one G c f i
  let S_low : Finset Idx := Finset.univ.filter fun x ↦ w x ≤ M
  let S_high : Finset Idx := Finset.univ.filter fun x ↦ M < w x
  have hpart : S_low.card + S_high.card = threePathComponentCount G + c := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Idx))
      (p := fun x : Idx ↦ w x ≤ M)
    have hcard : (Finset.univ : Finset Idx).card = threePathComponentCount G + c := by
      rw [Finset.card_univ, Fintype.card_sum, ht_card, Fintype.card_fin]
    simpa [S_low, S_high, not_le, hcard] using h1
  have hlow_le : S_low.card ≤ internalEdgeCount G := by
    have hmap : ∀ x ∈ S_low, ∃ eG : internalEdgeSet G,
        f ((unionThreePathsEdgeEquiv G c).symm (.inl eG.1)) = w x := by
      intro x hx
      have hwx_le : w x ≤ (unionThreePaths G c).edgeSet.ncard := hM ▸ (Finset.mem_filter.mp hx).2
      have hwx_pos : 1 ≤ w x := by
        rw [hw_sum x]; have := hf_bij.one_le (ctrEdge (x, 0)); omega
      obtain ⟨e, he⟩ := hf_bij.exists_edge_eq hwx_pos hwx_le
      rcases e_eq : unionThreePathsEdgeEquiv G c e with eG | eP
      · have he_symm : (unionThreePathsEdgeEquiv G c).symm (.inl eG) = e := by
          rw [← e_eq, Equiv.symm_apply_apply]
        have hint : eG ∈ internalEdgeSet G := by
          rw [mem_internalEdgeSet_iff]
          intro v hv hleaf
          obtain ⟨v', hv'⟩ := Sym2.mem_iff_exists.mp hv
          have hadjG : G.Adj v v' := G.mem_edgeSet.mp (hv' ▸ eG.2)
          have hleafH : (unionThreePaths G c).IsLeaf (.inl v) :=
            (isLeaf_unionThreePaths_inl_iff G c v).mpr hleaf
          have hadjH : (unionThreePaths G c).Adj (.inl v) (.inl v') := by
            rwa [unionThreePaths_def, SimpleGraph.sum_adj_inl]
          have hlw : (unionThreePaths G c).inducedWeight f (.inl v) = w x := by
            rw [SimpleGraph.inducedWeight_of_isLeaf f hleafH hadjH]
            have hsub : (⟨s(.inl v, .inl v'), (unionThreePaths G c).mem_edgeSet.mpr hadjH⟩ :
                (unionThreePaths G c).edgeSet) = e := by
              apply Subtype.ext
              rw [← he_symm, coe_unionThreePathsEdgeEquiv_symm_inl, hv']; rfl
            rw [hsub, he]
          exact hctr_not_leaf x (hf_inj hlw ▸ hleafH)
        exact ⟨⟨eG, hint⟩, by rw [he_symm, he]⟩
      · exfalso
        obtain ⟨⟨j, k⟩, rfl⟩ := (disjointCopiesThreePathsEdgeEquiv c).surjective eP
        have he_eq : e = unionThreePathsRightEdge G c j k := by
          have h1 := congrArg (unionThreePathsEdgeEquiv G c).symm e_eq
          rw [Equiv.symm_apply_apply, disjointCopiesThreePathsEdgeEquiv_apply,
            ← unionThreePathsRightEdge_def] at h1
          exact h1
        fin_cases k
        · have hl := isLeaf_unionThreePaths_inr_zero G c j
          have hadj := adj_unionThreePaths_inr_zero_one G c j
          have hlw : (unionThreePaths G c).inducedWeight f (.inr ⟨j, 0⟩) = w x := by
            rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
            have hsub : (⟨s(.inr ⟨j, 0⟩, .inr ⟨j, 1⟩),
                (unionThreePaths G c).mem_edgeSet.mpr hadj⟩ :
                (unionThreePaths G c).edgeSet) = e :=
              Subtype.ext ((coe_unionThreePathsRightEdge_zero G c j).symm.trans
                (congrArg Subtype.val he_eq.symm))
            rw [hsub, he]
          exact hctr_not_leaf x (hf_inj hlw ▸ hl)
        · have hl := isLeaf_unionThreePaths_inr_two G c j
          have hadj := adj_unionThreePaths_inr_two_one G c j
          have hlw : (unionThreePaths G c).inducedWeight f (.inr ⟨j, 2⟩) = w x := by
            rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
            have hsub : (⟨s(.inr ⟨j, 2⟩, .inr ⟨j, 1⟩),
                (unionThreePaths G c).mem_edgeSet.mpr hadj⟩ :
                (unionThreePaths G c).edgeSet) = e :=
              Subtype.ext (Sym2.eq_swap.trans
                ((coe_unionThreePathsRightEdge_one G c j).symm.trans
                  (congrArg Subtype.val he_eq.symm)))
            rw [hsub, he]
          exact hctr_not_leaf x (hf_inj hlw ▸ hl)
    let _ : Fintype (internalEdgeSet G) := Fintype.ofFinite (internalEdgeSet G)
    choose g hg using hmap
    by_cases hne : S_low.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hcard_le : S_low.card ≤ (Finset.univ : Finset (internalEdgeSet G)).card :=
        Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ S_low then g x hx else g x₀ hx₀)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ heq ↦ by
            have hx₁' : x₁ ∈ S_low := Finset.mem_coe.mp hx₁
            have hx₂' : x₂ ∈ S_low := Finset.mem_coe.mp hx₂
            dsimp only at heq
            simp only [hx₁', hx₂', ↓reduceDIte] at heq
            exact hw_inj ((hg x₁ hx₁').symm.trans ((congrArg (fun z : internalEdgeSet G ↦
              f ((unionThreePathsEdgeEquiv G c).symm (.inl z.1))) heq).trans (hg x₂ hx₂'))))
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← internalEdgeCount_def] at hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  let s := S_high.card
  by_cases hs0 : s = 0
  · dsimp [s] at hs0; omega
  · have hs_pos : 1 ≤ s := by omega
    have hW_lb : s * (2 * M + s + 1) ≤ 2 * ∑ x ∈ S_high, w x := by
      have hsum_eq : ∑ y ∈ S_high.image w, y = ∑ x ∈ S_high, w x :=
        Finset.sum_image fun _ _ _ _ h ↦ hw_inj h
      have hcard_eq : (S_high.image w).card = s := Finset.card_image_of_injective S_high hw_inj
      rw [← hsum_eq, ← hcard_eq]
      exact two_mul_sum_ge_of_gt M fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (Finset.mem_filter.mp hx).2
    let L_high : Finset ℕ := (S_high ×ˢ Finset.univ).image (fun p ↦ f (ctrEdge p))
    have hL_inj : Function.Injective (fun p : Idx × Fin 2 ↦ f (ctrEdge p)) :=
      hf_bij.injective.comp hctrEdge_inj
    have hL_card : L_high.card = 2 * s := by
      rw [Finset.card_image_of_injective _ hL_inj, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, Nat.mul_comm]
    have hL_sum : ∑ y ∈ L_high, y = ∑ x ∈ S_high, w x := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hL_inj h), Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.sum_univ_two]; exact (hw_sum x).symm
    have hL_sub : L_high ⊆ Finset.Icc 1 M := fun y hy ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_Icc.mpr ⟨hf_bij.one_le _, hM ▸ hf_bij.le_ncard_edgeSet _⟩
    have hL_ub := two_mul_sum_le_of_subset_Icc hL_sub
    rw [hL_card, hL_sum] at hL_ub
    have h2s_le_2M : 2 * s ≤ 2 * M := by
      have := Finset.card_le_card hL_sub
      rw [hL_card, Nat.card_Icc, Nat.add_sub_cancel] at this; omega
    have hcomb : s * (2 * M + s + 1) ≤ (2 * s) * (2 * M - 2 * s + 1) := le_trans hW_lb hL_ub
    have hz_comb : (s : ℤ) * (2 * (M : ℤ) + (s : ℤ) + 1) ≤
        2 * (s : ℤ) * (2 * (M : ℤ) - 2 * (s : ℤ) + 1) := by
      have h1 : (((s * (2 * M + s + 1)) : ℕ) : ℤ) ≤
          (((2 * s) * (2 * M - 2 * s + 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hcomb
      push_cast [Int.ofNat_sub h2s_le_2M] at h1; linarith
    have h5s : 5 * (s : ℤ) ≤ 2 * (M : ℤ) + 1 := by nlinarith
    have hM_z : (M : ℤ) = (m : ℤ) + 2 * (c : ℤ) := by push_cast [M]; ring
    omega

/-- **Unconditional linear upper bound on $\tau(G)$**: for every finite-edge graph `G`,
`tau G ≤ 2 * G.edgeSet.ncard + 5 * (internalEdgeCount G - threePathComponentCount G) + 1`. -/
theorem tau_le_linear_bound {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet] :
    tau G ≤ ((2 * (G.edgeSet.ncard : ℤ) +
      5 * ((internalEdgeCount G : ℤ) - (threePathComponentCount G : ℤ)) + 1 : ℤ) : WithBot ℤ) :=
  tau_le_of_isAntimagic_bound fun _ ↦ c_le_linear_bound_of_isAntimagic

private lemma four_mul_natCard_le_six_mul_edge_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) {c : ℕ}
    (h : (unionThreePaths G c).IsAntimagic) :
    4 * Nat.card V ≤ 6 * G.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨f, _, hf_inj⟩ := SimpleGraph.isAntimagic_iff.mp h
  have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    obtain ⟨w, hw⟩ := hno_iso v
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
  let L : Finset V := Finset.univ.filter fun v ↦ G.degree v = 1
  let I : Finset V := Finset.univ.filter fun v ↦ 2 ≤ G.degree v
  have hLI_disj : Disjoint L I := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hLI_union : L ∪ I = Finset.univ := by
    ext v
    refine ⟨fun _ ↦ Finset.mem_univ v, fun _ ↦ ?_⟩
    by_cases h1 : G.degree v = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
    · have h2 : 2 ≤ G.degree v := by have := hdeg_pos v; omega
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
  have hn_eq : L.card + I.card = Nat.card V := by
    rw [← Finset.card_union_of_disjoint hLI_disj, hLI_union, Finset.card_univ,
      Nat.card_eq_fintype_card]
  have hleaf_nb_in_I : ∀ v ∈ L, ∀ w : V, G.Adj v w → w ∈ I := by
    intro v hv w hadj
    have hv_leaf : G.IsLeaf v :=
      SimpleGraph.isLeaf_iff_degree_eq_one.mpr (Finset.mem_filter.mp hv).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    by_contra hlt
    have hw_deg1 : G.degree w = 1 := by have := hdeg_pos w; omega
    have hw_leaf : G.IsLeaf w := SimpleGraph.isLeaf_iff_degree_eq_one.mpr hw_deg1
    have hvH : (unionThreePaths G c).IsLeaf (.inl v) :=
      (isLeaf_unionThreePaths_inl_iff G c v).mpr hv_leaf
    have hwH : (unionThreePaths G c).IsLeaf (.inl w) :=
      (isLeaf_unionThreePaths_inl_iff G c w).mpr hw_leaf
    have hadjH : (unionThreePaths G c).Adj (.inl v) (.inl w) := by
      rwa [unionThreePaths_def, SimpleGraph.sum_adj_inl]
    have heq_w : (unionThreePaths G c).inducedWeight f (.inl v) =
        (unionThreePaths G c).inducedWeight f (.inl w) := by
      rw [SimpleGraph.inducedWeight_of_isLeaf f hvH hadjH,
        SimpleGraph.inducedWeight_of_isLeaf f hwH hadjH.symm]
      exact congrArg f (Subtype.ext Sym2.eq_swap)
    exact G.ne_of_adj hadj (Sum.inl.inj (hf_inj heq_w))
  let P : Finset (V × V) := (L ×ˢ I).filter fun p ↦ G.Adj p.1 p.2
  have hP_card_L : P.card = L.card := by
    have hsum : P.card = ∑ v ∈ L, (I.filter (G.Adj v)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    rw [hsum]
    have h1 : ∀ v ∈ L, (I.filter (G.Adj v)).card = 1 := fun v hv ↦ by
      have hsub : G.neighborFinset v = I.filter (G.Adj v) := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun hw ↦ ⟨hleaf_nb_in_I v hv w hw, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩
      rw [← hsub, SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.mem_filter.mp hv).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  have hP_card_I : P.card = ∑ w ∈ I, (L.filter (G.Adj · w)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  have hfib_le : ∀ w ∈ I, (L.filter (G.Adj · w)).card + 4 ≤ 3 * G.degree w := fun w hw ↦ by
    have hsub : L.filter (G.Adj · w) ⊆ G.neighborFinset w := fun v hv ↦
      (G.mem_neighborFinset w v).mpr (Finset.mem_filter.mp hv).2.symm
    have hle : (L.filter (G.Adj · w)).card ≤ G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
    have h2 : 2 ≤ G.degree w := (Finset.mem_filter.mp hw).2
    omega
  have hsum_I : L.card + 4 * I.card ≤ 3 * ∑ w ∈ I, G.degree w := by
    have h1 := Finset.sum_le_sum hfib_le
    rw [Finset.sum_add_distrib, ← hP_card_I, hP_card_L, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm I.card 4, ← Finset.mul_sum] at h1
    exact h1
  have hsum_L : ∑ v ∈ L, G.degree v = L.card := by
    rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const,
      smul_eq_mul, Nat.mul_one]
  have hhand : L.card + ∑ w ∈ I, G.degree w = 2 * G.edgeSet.ncard := by
    rw [← hsum_L, ← Finset.sum_union hLI_disj, hLI_union, G.sum_degrees_eq_twice_card_edges,
      SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  omega

/-- **Quadratic upper bound on $P_3$ copies for graphs without isolated vertices**: if a finite
graph `G` has no isolated vertices and `unionThreePaths G c` is antimagic, then
`(c : ℝ) ≤ (3 + 2 * √2) * (m - n) + (1 + √2) * (m + 1/2)`. -/
theorem c_le_quadratic_bound_of_isAntimagic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) {c : ℕ}
    (h : (unionThreePaths G c).IsAntimagic) :
    (c : ℝ) ≤ (3 + 2 * Real.sqrt 2) * ((G.edgeSet.ncard : ℝ) - (Nat.card V : ℝ)) +
      (1 + Real.sqrt 2) * ((G.edgeSet.ncard : ℝ) + 1 / 2) := by
  classical
  have h4n_6m : 4 * Nat.card V ≤ 6 * G.edgeSet.ncard :=
    four_mul_natCard_le_six_mul_edge_ncard hno_iso h
  obtain ⟨f, hf_bij, hf_inj⟩ := SimpleGraph.isAntimagic_iff.mp h
  let VH := V ⊕ (Σ _ : Fin c, Fin 3)
  let _ : Fintype VH := Fintype.ofFinite VH
  let _ : Fintype (unionThreePaths G c).edgeSet := Fintype.ofFinite _
  let n := Nat.card V
  let m := G.edgeSet.ncard
  let N := n + 3 * c
  let M := m + 2 * c
  have hN : Fintype.card VH = N := by
    rw [← Nat.card_eq_fintype_card, natCard_unionThreePaths_verts]
  have hM : (unionThreePaths G c).edgeSet.ncard = M := ncard_edgeSet_unionThreePaths G c
  have hw_pos : ∀ u : VH, 0 < (unionThreePaths G c).inducedWeight f u := by
    rintro (v | ⟨i, k⟩)
    · obtain ⟨w, hw⟩ := hno_iso v
      have hadj : (unionThreePaths G c).Adj (.inl v) (.inl w) := by
        rwa [unionThreePaths_def, SimpleGraph.sum_adj_inl]
      let e : (unionThreePaths G c).edgeSet :=
        ⟨s(.inl v, .inl w), (unionThreePaths G c).mem_edgeSet.mpr hadj⟩
      rw [SimpleGraph.inducedWeight_def]
      have he_mem : e ∈ (Set.toFinite {e' : (unionThreePaths G c).edgeSet |
          e'.1 ∈ (unionThreePaths G c).incidenceSet (.inl v)}).toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨e.2, Sym2.mem_mk_left _ _⟩
      have hle := Finset.single_le_sum (f := (f : (unionThreePaths G c).edgeSet → ℕ))
        (fun _ _ ↦ Nat.zero_le _) he_mem
      have h1 := hf_bij.one_le e; omega
    · have hadj : ∃ k' : Fin 3, (unionThreePaths G c).Adj (.inr ⟨i, k⟩) (.inr ⟨i, k'⟩) := by
        fin_cases k
        · exact ⟨1, adj_unionThreePaths_inr_zero_one G c i⟩
        · exact ⟨0, (adj_unionThreePaths_inr_zero_one G c i).symm⟩
        · exact ⟨1, adj_unionThreePaths_inr_two_one G c i⟩
      obtain ⟨k', hk'⟩ := hadj
      let e : (unionThreePaths G c).edgeSet :=
        ⟨s(.inr ⟨i, k⟩, .inr ⟨i, k'⟩), (unionThreePaths G c).mem_edgeSet.mpr hk'⟩
      rw [SimpleGraph.inducedWeight_def]
      have he_mem : e ∈ (Set.toFinite {e' : (unionThreePaths G c).edgeSet |
          e'.1 ∈ (unionThreePaths G c).incidenceSet (.inr ⟨i, k⟩)}).toFinset := by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨e.2, Sym2.mem_mk_left _ _⟩
      have hle := Finset.single_le_sum (f := (f : (unionThreePaths G c).edgeSet → ℕ))
        (fun _ _ ↦ Nat.zero_le _) he_mem
      have h1 := hf_bij.one_le e; omega
  let W : Finset ℕ := Finset.univ.image ((unionThreePaths G c).inducedWeight f)
  have hW_card : W.card = N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hN]
  have hW_lb : N * (N + 1) ≤ 2 * ∑ u : VH, (unionThreePaths G c).inducedWeight f u := by
    have h1 := two_mul_sum_ge_of_gt 0 (W := W) fun y hy ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy; exact hw_pos u
    rwa [hW_card, Nat.mul_zero, zero_add, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)] at h1
  let fFn : (unionThreePaths G c).edgeSet → ℕ := f
  have hsum_edges : 2 * ∑ e : (unionThreePaths G c).edgeSet, f e = M * (M + 1) := by
    have himg : Finset.univ.image fFn = Finset.Icc 1 M := by
      ext y; rw [Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨e, _, he⟩ ↦ ⟨he ▸ hf_bij.one_le e, he ▸ hM ▸ hf_bij.le_ncard_edgeSet e⟩,
        fun ⟨h1, h2⟩ ↦
          let ⟨e, he⟩ := hf_bij.exists_edge_eq h1 (hM.symm ▸ h2)
          ⟨e, Finset.mem_univ e, he⟩⟩
    change 2 * ∑ e, fFn e = M * (M + 1)
    rw [show (∑ e, fFn e) = ∑ y ∈ Finset.Icc 1 M, y by
      rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ hf_bij.injective h)], sum_Icc_one_eq M]
    obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self M).two_dvd; rw [hq]; omega
  have hquad_nat : N * (N + 1) ≤ 2 * (M * (M + 1)) :=
    calc N * (N + 1) ≤ 2 * ∑ u : VH, (unionThreePaths G c).inducedWeight f u := hW_lb
      _ = 2 * (2 * ∑ e, f e) := congrArg (2 * ·) (SimpleGraph.sum_inducedWeight f)
      _ = 2 * (M * (M + 1)) := congrArg (2 * ·) hsum_edges
  have hquad_real : ((n : ℝ) + 3 * (c : ℝ)) * ((n : ℝ) + 3 * (c : ℝ) + 1) ≤
      2 * (((m : ℝ) + 2 * (c : ℝ)) * ((m : ℝ) + 2 * (c : ℝ) + 1)) := by
    have hz : ((N * (N + 1) : ℕ) : ℝ) ≤ ((2 * (M * (M + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hquad_nat
    dsimp [N, M] at hz; push_cast at hz; exact hz
  let A : ℝ := 8 * (m : ℝ) - 6 * (n : ℝ) + 1
  let B : ℝ := 6 * (m : ℝ) - 4 * (n : ℝ) + 1
  have hB_pos : 1 ≤ B := by
    have h46 : 4 * (n : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast h4n_6m
    dsimp [B]; linarith
  have hsq : (2 * (c : ℝ) - A) ^ 2 + 1 ≤ 2 * B ^ 2 := by dsimp [A, B]; nlinarith
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtB_sq : (Real.sqrt 2 * B) ^ 2 = 2 * B ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hlin : 2 * (c : ℝ) - A ≤ Real.sqrt 2 * B := by
    by_contra hgt; push Not at hgt
    have hprod_pos : 0 < Real.sqrt 2 * B := mul_pos hsqrt2_pos (by linarith)
    nlinarith
  have hrhs_eq : (A + Real.sqrt 2 * B) / 2 =
      (3 + 2 * Real.sqrt 2) * ((m : ℝ) - (n : ℝ)) +
        (1 + Real.sqrt 2) * ((m : ℝ) + 1 / 2) := by dsimp [A, B]; ring
  linarith

/-- For every finite graph `G` without isolated vertices, if `unionThreePaths G c` is antimagic,
then `(c : ℤ) ≤ beta G`. -/
theorem c_le_beta_of_isAntimagic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) {c : ℕ}
    (h : (unionThreePaths G c).IsAntimagic) :
    (c : ℤ) ≤ beta G := by
  rw [beta_def, le_min_iff]
  exact ⟨Int.le_floor.mpr (by exact_mod_cast c_le_quadratic_bound_of_isAntimagic hno_iso h),
    c_le_linear_bound_of_isAntimagic h⟩

/-- **Chaves–Le–Lin–Liu–Shurman upper bound**: for every finite graph `G` without isolated
vertices, `tau G ≤ beta G`. -/
theorem tau_le_beta {V : Type*} [Finite V] (G : SimpleGraph V)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w) :
    tau G ≤ (beta G : WithBot ℤ) :=
  tau_le_of_isAntimagic_bound fun _ ↦ c_le_beta_of_isAntimagic hno_iso

/-! ### 3. Isolated-Vertex Counterexample to Unrestricted $\tau(G) \le \beta(G)$ -/

/-- The 6-vertex, 4-edge graph $K_1 + S_{1,2}$ obtained by adding a single isolated vertex to the
double star `SimpleGraph.doubleStar 1 2`. -/
abbrev isolatedDoubleStarCounterexample :
    SimpleGraph (Unit ⊕ (Option (Fin 1) ⊕ Option (Fin 2))) :=
  (⊥ : SimpleGraph Unit) ⊕g SimpleGraph.doubleStar 1 2

private lemma isAntimagic_bot_sum_of_no_isolated {W : Type*} [Finite W] {H : SimpleGraph W}
    (hno_iso : ∀ v : W, ∃ w : W, H.Adj v w) (hH : H.IsAntimagic) :
    ((⊥ : SimpleGraph Unit) ⊕g H).IsAntimagic := by
  classical
  obtain ⟨f', hf'_bij, hf'_inj⟩ := SimpleGraph.isAntimagic_iff.mp hH
  let G₀ := (⊥ : SimpleGraph Unit) ⊕g H
  have hempty : IsEmpty (⊥ : SimpleGraph Unit).edgeSet :=
    ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ _ _ => simp at he⟩
  let φE : G₀.edgeSet ≃ H.edgeSet :=
    SimpleGraph.edgeSetSumEquiv.trans (Equiv.emptySum _ _)
  have hncard : G₀.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr φE
  let f : G₀.EdgeLabeling ℕ := fun e ↦ f' (φE e)
  have hf_bij : G₀.IsBijectiveEdgeLabeling f := by
    rw [SimpleGraph.isBijectiveEdgeLabeling_iff, hncard]
    refine ⟨fun e _ ↦ ⟨hf'_bij.one_le (φE e), hf'_bij.le_ncard_edgeSet (φE e)⟩,
      fun _ _ _ _ h ↦ φE.injective (hf'_bij.injective h), fun y ⟨h1, h2⟩ ↦ ?_⟩
    obtain ⟨e', he'⟩ := hf'_bij.exists_edge_eq h1 h2
    exact ⟨φE.symm e', Set.mem_univ _, by dsimp [f]; rw [Equiv.apply_symm_apply, he']⟩
  have hw_inl : G₀.inducedWeight f (.inl ()) = 0 :=
    SimpleGraph.inducedWeight_eq_zero_of_forall_not_adj f fun z hz ↦ by
      rcases z with _ | _ <;> simp [G₀] at hz
  have hw_inr : ∀ v : W, G₀.inducedWeight f (.inr v) = H.inducedWeight f' v := fun v ↦ by
    rw [SimpleGraph.inducedWeight_def, SimpleGraph.inducedWeight_def]
    refine (Finset.sum_bij (fun e' _ ↦ φE.symm e') (fun e' he' ↦ ?_)
      (fun _ _ _ _ h ↦ φE.symm.injective h) (fun e he ↦ ?_)
      (fun e' _ ↦ by dsimp [f]; rw [Equiv.apply_symm_apply])).symm
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he' ⊢
      refine ⟨(φE.symm e').2, ?_⟩
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he'.2
      have hcoe : ((φE.symm e' : G₀.edgeSet) : Sym2 (Unit ⊕ W)) = Sym2.map Sum.inr e'.1 :=
        SimpleGraph.coe_edgeSetSumEquiv_symm_inr e'
      change .inr v ∈ (φE.symm e').1
      rw [hcoe, hw]; exact Sym2.mem_mk_left _ _
    · refine ⟨φE e, ?_, φE.symm_apply_apply e⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he ⊢
      refine ⟨(φE e).2, ?_⟩
      have hcoe : (e : Sym2 (Unit ⊕ W)) = Sym2.map Sum.inr (φE e).1 := by
        have := SimpleGraph.coe_edgeSetSumEquiv_symm_inr (G := (⊥ : SimpleGraph Unit)) (φE e)
        rwa [show SimpleGraph.edgeSetSumEquiv.symm (.inr (φE e)) = e from φE.symm_apply_apply e]
          at this
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp he.2
      obtain ⟨u, w, huw⟩ := Sym2.exists.mp ⟨(φE e).1, rfl⟩
      rw [hcoe, huw] at hz
      change v ∈ (φE e).1; rw [huw]
      rcases Sym2.eq_iff.mp hz.symm with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h1 ▸ Sym2.mem_mk_left _ _
      · exact Sum.inr.inj h1 ▸ Sym2.mem_mk_right _ _
  have hw_pos : ∀ v : W, 0 < H.inducedWeight f' v := fun v ↦ by
    obtain ⟨w, hw⟩ := hno_iso v
    let e' : H.edgeSet := ⟨s(v, w), H.mem_edgeSet.mpr hw⟩
    rw [SimpleGraph.inducedWeight_def]
    have hmem : e' ∈ (Set.toFinite {x : H.edgeSet | x.1 ∈ H.incidenceSet v}).toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨e'.2, Sym2.mem_mk_left _ _⟩
    have hle := Finset.single_le_sum (f := (f' : H.edgeSet → ℕ)) (fun _ _ ↦ Nat.zero_le _) hmem
    have h1 := hf'_bij.one_le e'; omega
  refine SimpleGraph.isAntimagic_iff.mpr ⟨f, SimpleGraph.isAntimagicLabeling_iff.mpr ⟨hf_bij, ?_⟩⟩
  rintro (⟨⟩ | v₁) (⟨⟩ | v₂) heq
  · rfl
  · exfalso; rw [hw_inl, hw_inr] at heq; have := hw_pos v₂; omega
  · exfalso; rw [hw_inr, hw_inl] at heq; have := hw_pos v₁; omega
  · rw [hw_inr, hw_inr] at heq; exact congrArg Sum.inr (hf'_inj heq)

/-- Every vertex of `SimpleGraph.doubleStar a b` has at least one neighbor (zero isolated
vertices). -/
theorem doubleStar_no_isolated (a b : ℕ) (v : Option (Fin a) ⊕ Option (Fin b)) :
    ∃ w, (SimpleGraph.doubleStar a b).Adj v w := by
  rcases v with (_ | _) | (_ | _)
  · exact ⟨.inr none, by simp⟩
  · exact ⟨.inl none, by simp⟩
  · exact ⟨.inl none, by simp⟩
  · exact ⟨.inr none, by simp⟩

/-- `isolatedDoubleStarCounterexample` ($K_1 + S_{1,2}$) is antimagic, realized by assigning `4`
to the internal edge, `1` to the left leaf edge, and `2, 3` to the right leaf edges (yielding
distinct vertex weights `0, 1, 2, 3, 5, 9`). -/
theorem isAntimagic_isolatedDoubleStarCounterexample :
    isolatedDoubleStarCounterexample.IsAntimagic := by
  have hS12 : (SimpleGraph.doubleStar 1 2).IsAntimagic := by
    refine (unionThreePathsZeroIso (SimpleGraph.doubleStar 1 2)).isAntimagic_iff.mp ?_
    exact isAntimagic_of_partition_weights (a := 1) (b := 2) (c := 0) 4 {1} {2, 3} Fin.elim0
      rfl rfl (fun i ↦ i.elim0) (by decide) (fun i ↦ i.elim0) (by decide) (fun i ↦ i.elim0)
      (fun i ↦ i.elim0) (Or.inr (by decide)) (Or.inr (by decide))
  exact isAntimagic_bot_sum_of_no_isolated (doubleStar_no_isolated 1 2) hS12

/-- `0 ≤ tau isolatedDoubleStarCounterexample` since $K_1 + S_{1,2}$ is antimagic. -/
theorem zero_le_tau_isolatedDoubleStarCounterexample :
    ((0 : ℤ) : WithBot ℤ) ≤ tau isolatedDoubleStarCounterexample :=
  le_tau_iff (c := 0).mpr fun c' hc' ↦ by
    obtain rfl : c' = 0 := by omega
    exact (unionThreePathsZeroIso _).isAntimagic_iff.mpr
      isAntimagic_isolatedDoubleStarCounterexample

/-- Evaluation `beta isolatedDoubleStarCounterexample = -1`. -/
theorem beta_isolatedDoubleStarCounterexample :
    beta isolatedDoubleStarCounterexample = -1 := by
  let G₀ := isolatedDoubleStarCounterexample
  have hm : G₀.edgeSet.ncard = 4 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr SimpleGraph.edgeSetSumEquiv, Nat.card_sum,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_edgeSet_doubleStar]
    have hempty : (⊥ : SimpleGraph Unit).edgeSet = ∅ := by ext e; simp
    rw [hempty, Set.ncard_empty]
  have hn : Nat.card (Unit ⊕ (Option (Fin 1) ⊕ Option (Fin 2))) = 6 := by
    simp [Nat.card_eq_fintype_card]
  have hfloor : ⌊(3 + 2 * Real.sqrt 2) * ((4 : ℝ) - (6 : ℝ)) +
      (1 + Real.sqrt 2) * ((4 : ℝ) + 1 / 2)⌋ = -1 := by
    rw [Int.floor_eq_iff]
    have hgt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlt : Real.sqrt 2 < (3 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    constructor <;> push_cast <;> linarith
  have ht : threePathComponentCount G₀ = 0 := by
    rw [threePathComponentCount_def]
    suffices hempty :
        {K : G₀.ConnectedComponent | Nonempty (G₀.induce K.supp ≃g SimpleGraph.pathGraph 3)} = ∅ by
      rw [hempty, Set.ncard_empty]
    ext K; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_nonempty_iff]
    refine ⟨fun φ ↦ ?_⟩
    rcases h0 : (φ.symm 0).1 with ⟨⟩ | x
    · have hadj : (G₀.induce K.supp).Adj (φ.symm 0) (φ.symm 1) :=
        φ.symm.map_rel_iff.mpr pathGraph_three_adj_zero_one'
      change G₀.Adj (φ.symm 0).1 (φ.symm 1).1 at hadj
      rcases h1 : (φ.symm 1).1 with _ | _ <;>
        simp [G₀, isolatedDoubleStarCounterexample, h0, h1] at hadj
    · have hconn := (SimpleGraph.isTree_doubleStar 1 2).connected
      have hinr_mem : ∀ y : Option (Fin 1) ⊕ Option (Fin 2), Sum.inr y ∈ K.supp := fun y ↦ by
        obtain ⟨p⟩ := hconn x y
        have hreach : G₀.Reachable (.inr x) (.inr y) :=
          ⟨p.map ⟨Sum.inr, fun {_ _} h ↦ SimpleGraph.sum_adj_inr.mpr h⟩⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hxK : G₀.connectedComponentMk (.inr x) = K :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (h0 ▸ (φ.symm 0).2)
        exact (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans hxK
      have hcard_supp : 5 ≤ Nat.card K.supp := by
        have hinj : Function.Injective (fun y : Option (Fin 1) ⊕ Option (Fin 2) ↦
            (⟨.inr y, hinr_mem y⟩ : K.supp)) :=
          fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)
        have hle : Nat.card (Option (Fin 1) ⊕ Option (Fin 2)) ≤ Nat.card K.supp :=
          Nat.card_le_card_of_injective _ hinj
        have h5 : Nat.card (Option (Fin 1) ⊕ Option (Fin 2)) = 5 := by
          simp [Nat.card_eq_fintype_card]
        omega
      have hcard3 : Nat.card K.supp = 3 := by
        rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
  rw [beta_def, hm, hn, ht]
  have hfloor' : ⌊(3 + 2 * Real.sqrt 2) * (((4 : ℕ) : ℝ) - ((6 : ℕ) : ℝ)) +
      (1 + Real.sqrt 2) * (((4 : ℕ) : ℝ) + 1 / 2)⌋ = -1 := by exact_mod_cast hfloor
  rw [hfloor']
  have hlin_ge : (-1 : ℤ) ≤ 2 * (4 : ℤ) + 5 * ((internalEdgeCount G₀ : ℤ) - (0 : ℤ)) + 1 := by
    omega
  exact min_eq_left hlin_ge

/-- Explicit violation `¬ (tau isolatedDoubleStarCounterexample ≤ beta ...)` when isolated vertices
are permitted. -/
theorem not_tau_le_beta_isolatedDoubleStarCounterexample :
    ¬ (tau isolatedDoubleStarCounterexample ≤
      (beta isolatedDoubleStarCounterexample : WithBot ℤ)) := by
  intro hle
  have h0 := le_trans zero_le_tau_isolatedDoubleStarCounterexample hle
  rw [beta_isolatedDoubleStarCounterexample, WithBot.coe_le_coe] at h0
  omega

/-- There exists a finite graph `G` (with an isolated vertex) violating `tau G ≤ beta G`. -/
theorem exists_counterexample_tau_le_beta :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ (tau G ≤ (beta G : WithBot ℤ)) :=
  ⟨Unit ⊕ (Option (Fin 1) ⊕ Option (Fin 2)), inferInstance, isolatedDoubleStarCounterexample,
    not_tau_le_beta_isolatedDoubleStarCounterexample⟩

/-! ### 4. Double-Star Invariants, Equations (1)–(2), and Table 1 Evaluations -/

/-- When `1 ≤ a`, `SimpleGraph.doubleStar a b` has at least `3` vertices and therefore is never
isomorphic to `SimpleGraph.pathGraph 2`. -/
theorem isEmpty_doubleStar_iso_pathGraph_two {a b : ℕ} (ha : 1 ≤ a) :
    IsEmpty (SimpleGraph.doubleStar a b ≃g SimpleGraph.pathGraph 2) := by
  refine ⟨fun φ ↦ ?_⟩
  have h1 := Nat.card_congr φ.toEquiv
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option,
    Fintype.card_fin] at h1
  omega

private lemma natCard_supp_doubleStar (a b : ℕ)
    (K : (SimpleGraph.doubleStar a b).ConnectedComponent) :
    Nat.card K.supp = a + b + 2 := by
  have hconn := (SimpleGraph.isTree_doubleStar a b).connected
  obtain ⟨v₀, hv₀⟩ := K.nonempty_supp
  have hsupp_univ : K.supp = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.eq.mpr (hconn x v₀)).trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv₀)
  rw [hsupp_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- When `1 ≤ a`, no connected component of `SimpleGraph.doubleStar a b` is isomorphic to
`SimpleGraph.pathGraph 2`. -/
theorem isEmpty_doubleStar_component_iso_pathGraph_two {a b : ℕ} (ha : 1 ≤ a)
    (K : (SimpleGraph.doubleStar a b).ConnectedComponent) :
    IsEmpty ((SimpleGraph.doubleStar a b).induce K.supp ≃g SimpleGraph.pathGraph 2) := by
  refine ⟨fun φ ↦ ?_⟩
  have hcard := natCard_supp_doubleStar a b K
  have hcard2 : Nat.card K.supp = 2 := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- For `1 ≤ a` and `1 ≤ b`, `SimpleGraph.doubleStar a b` has `internalEdgeCount = 1`. -/
theorem internalEdgeCount_doubleStar {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    internalEdgeCount (SimpleGraph.doubleStar a b) = 1 := by
  have hleaf_iff : ∀ v : Option (Fin a) ⊕ Option (Fin b),
      ¬ (SimpleGraph.doubleStar a b).IsLeaf v ↔ v = .inl none ∨ v = .inr none := by
    intro v
    rw [← SimpleGraph.mem_leafSet_iff, SimpleGraph.leafSet_doubleStar ha hb]
    by_cases h1 : v = .inl none <;> simp [h1]
  let eI : (SimpleGraph.doubleStar a b).edgeSet :=
    ⟨s(.inl none, .inr none), (SimpleGraph.mem_edgeSet _).mpr (by simp)⟩
  have hset : internalEdgeSet (SimpleGraph.doubleStar a b) = {eI} := by
    ext ⟨e, he⟩
    simp only [mem_internalEdgeSet_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · apply Subtype.ext
      induction e using Sym2.ind with
      | _ u v =>
        have hadj := (SimpleGraph.doubleStar a b).mem_edgeSet.mp he
        have hu := (hleaf_iff u).mp (h u (Sym2.mem_mk_left u v))
        have hv := (hleaf_iff v).mp (h v (Sym2.mem_mk_right u v))
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [eI, Sym2.eq_swap]
    · have he_eq : e = s(.inl none, .inr none) := congrArg Subtype.val h
      rw [he_eq]
      intro v hv; rw [hleaf_iff]; exact Sym2.mem_iff.mp hv
  rw [internalEdgeCount_def, hset, Set.ncard_singleton]

/-- For `1 ≤ a` and `1 ≤ b`, `SimpleGraph.doubleStar a b` has `threePathComponentCount = 0`. -/
theorem threePathComponentCount_doubleStar {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    threePathComponentCount (SimpleGraph.doubleStar a b) = 0 := by
  rw [threePathComponentCount_def]
  suffices hempty : {K : (SimpleGraph.doubleStar a b).ConnectedComponent |
      Nonempty ((SimpleGraph.doubleStar a b).induce K.supp ≃g SimpleGraph.pathGraph 3)} = ∅ by
    rw [hempty, Set.ncard_empty]
  ext K; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_nonempty_iff]
  refine ⟨fun φ ↦ ?_⟩
  have hcard := natCard_supp_doubleStar a b K
  have hcard3 : Nat.card K.supp = 3 := by
    rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- For `1 ≤ a` and `1 ≤ b`, `beta (SimpleGraph.doubleStar a b)` simplifies to
`min (tauZero (a + b + 1)) (tauLinear (a + b + 1) 6)`. -/
theorem beta_doubleStar {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    beta (SimpleGraph.doubleStar a b) =
      min (tauZero (a + b + 1)) (tauLinear (a + b + 1) 6) := by
  have hm : (SimpleGraph.doubleStar a b).edgeSet.ncard = a + b + 1 :=
    ncard_edgeSet_doubleStar a b
  have hn : Nat.card (Option (Fin a) ⊕ Option (Fin b)) = a + b + 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin, Fintype.card_fin]
    omega
  rw [beta_def, hm, hn, internalEdgeCount_doubleStar ha hb,
    threePathComponentCount_doubleStar ha hb, tauZero_def, tauLinear_def]
  have heq : (3 + 2 * Real.sqrt 2) * (((a + b + 1 : ℕ) : ℝ) - ((a + b + 2 : ℕ) : ℝ)) +
      (1 + Real.sqrt 2) * (((a + b + 1 : ℕ) : ℝ) + 1 / 2) =
      (1 + Real.sqrt 2) * (((a + b + 1 : ℕ) : ℝ) - 3 / 2) - 1 := by push_cast; ring
  rw [heq, Int.floor_sub_one]; rfl

/-- `tauZero` is monotone on `ℕ`. -/
theorem tauZero_mono : Monotone tauZero := by
  intro m₁ m₂ hm
  rw [tauZero_def, tauZero_def]
  refine sub_le_sub_right (Int.floor_mono ?_) 1
  have hpos : (0 : ℝ) ≤ 1 + Real.sqrt 2 := by positivity
  have hm_r : ((m₁ : ℝ) - 3 / 2) ≤ ((m₂ : ℝ) - 3 / 2) := by
    have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
    linarith
  exact mul_le_mul_of_nonneg_left hm_r hpos

private lemma sqrt_two_gt : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_lt : Real.sqrt 2 < (14143 : ℝ) / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma tauZero_eq {m : ℕ} {z : ℤ}
    (hlb : (z : ℝ) + 1 ≤ (1 + 14142 / 10000) * ((m : ℝ) - 3 / 2))
    (hub : (1 + 14143 / 10000) * ((m : ℝ) - 3 / 2) < (z : ℝ) + 2)
    (hm : 2 ≤ m := by decide) :
    tauZero m = z := by
  rw [tauZero_def, sub_eq_iff_eq_add, Int.floor_eq_iff]
  have hm_pos : (0 : ℝ) < (m : ℝ) - 3 / 2 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h1 := mul_lt_mul_of_pos_right (add_lt_add_left sqrt_two_gt 1) hm_pos
  have h2 := mul_lt_mul_of_pos_right (add_lt_add_left sqrt_two_lt 1) hm_pos
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- For `26 ≤ m`, `tauLinear m 6 = 2 * m + 6 ≤ tauZero m`. -/
theorem tauLinear_six_le_tauZero {m : ℕ} (hm : 26 ≤ m) :
    tauLinear m 6 ≤ tauZero m := by
  rw [tauLinear_def, tauZero_def, le_sub_iff_add_le, Int.le_floor]
  have hm_r : (26 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) - 3 / 2 := by linarith
  have h1 := mul_lt_mul_of_pos_right (add_lt_add_left sqrt_two_gt 1) hm_pos
  push_cast; linarith

/-- For `m ≤ 25`, `tauZero m ≤ tauLinear m 5` (and hence `tauZero m < tauLinear m 6`). -/
theorem tauZero_le_tauLinear_five {m : ℕ} (hm : m ≤ 25) :
    tauZero m ≤ tauLinear m 5 := by
  rw [tauZero_def, tauLinear_def]
  suffices hfl : ⌊(1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2)⌋ ≤ 2 * (m : ℤ) + 6 by omega
  rw [Int.floor_le_iff]
  by_cases hm2 : 2 ≤ m
  · have hm_r : (m : ℝ) ≤ 25 := by exact_mod_cast hm
    have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) - 3 / 2 := by linarith
    have h2 := mul_lt_mul_of_pos_right (add_lt_add_left sqrt_two_lt 1) hm_pos
    push_cast; linarith
  · have hm1 : m ≤ 1 := by omega
    have hm_r : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
    have hneg : (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    push_cast; linarith

/-- For `1 ≤ a`, `1 ≤ b`, and `26 ≤ a + b + 1`, `beta (SimpleGraph.doubleStar a b)` equals
`2 * (a + b + 1) + 6`. -/
theorem beta_doubleStar_of_ge_twentySix {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : 26 ≤ a + b + 1) :
    beta (SimpleGraph.doubleStar a b) = 2 * (a + b + 1 : ℤ) + 6 := by
  rw [beta_doubleStar ha hb, min_eq_right (tauLinear_six_le_tauZero hm), tauLinear_def]
  push_cast; ring

/-- Linear regime double-star upper bound: for `1 ≤ a`, `1 ≤ b`, and `26 ≤ a + b + 1`,
`tau (SimpleGraph.doubleStar a b) ≤ 2 * (a + b + 1) + 6`. -/
theorem tau_doubleStar_le_of_ge_twentySix {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : 26 ≤ a + b + 1) :
    tau (SimpleGraph.doubleStar a b) ≤ ((2 * (a + b + 1 : ℤ) + 6 : ℤ) : WithBot ℤ) := by
  rw [← beta_doubleStar_of_ge_twentySix ha hb hm]
  exact tau_le_beta _ (doubleStar_no_isolated a b)

/-- For `1 ≤ a`, `1 ≤ b`, and `a + b + 1 ≤ 25`, `beta (SimpleGraph.doubleStar a b)` equals
`tauZero (a + b + 1)`. -/
theorem beta_doubleStar_of_le_twentyFive {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : a + b + 1 ≤ 25) :
    beta (SimpleGraph.doubleStar a b) = tauZero (a + b + 1) := by
  rw [beta_doubleStar ha hb]
  refine min_eq_left ?_
  have h5 := tauZero_le_tauLinear_five hm
  rw [tauLinear_def] at h5 ⊢; omega

/-- Quadratic regime double-star upper bound: for `1 ≤ a`, `1 ≤ b`, and `a + b + 1 ≤ 25`,
`tau (SimpleGraph.doubleStar a b) ≤ tauZero (a + b + 1)`. -/
theorem tau_doubleStar_le_of_le_twentyFive {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : a + b + 1 ≤ 25) :
    tau (SimpleGraph.doubleStar a b) ≤ (tauZero (a + b + 1) : WithBot ℤ) := by
  rw [← beta_doubleStar_of_le_twentyFive ha hb hm]
  exact tau_le_beta _ (doubleStar_no_isolated a b)

/-- Real-valued quadratic bound for $S_{a,b} + c P_3$: if
`unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic, then
`(c : ℝ) ≤ (1 + √2) * ((a + b + 1 : ℝ) - 3/2) - 1`. -/
theorem c_real_le_of_isAntimagic_doubleStar {a b c : ℕ}
    (h : (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic) :
    (c : ℝ) ≤ (1 + Real.sqrt 2) * ((a + b + 1 : ℝ) - 3 / 2) - 1 := by
  have hq := c_le_quadratic_bound_of_isAntimagic (doubleStar_no_isolated a b) h
  have hm : (SimpleGraph.doubleStar a b).edgeSet.ncard = a + b + 1 :=
    ncard_edgeSet_doubleStar a b
  have hn : Nat.card (Option (Fin a) ⊕ Option (Fin b)) = a + b + 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin, Fintype.card_fin]
    omega
  rw [hm, hn] at hq
  have heq : (3 + 2 * Real.sqrt 2) * (((a + b + 1 : ℕ) : ℝ) - ((a + b + 2 : ℕ) : ℝ)) +
      (1 + Real.sqrt 2) * (((a + b + 1 : ℕ) : ℝ) + 1 / 2) =
      (1 + Real.sqrt 2) * ((a + b + 1 : ℝ) - 3 / 2) - 1 := by push_cast; ring
  linarith

/-- Integer quadratic bound for $S_{a,b} + c P_3$: if
`unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic, then
`(c : ℤ) ≤ tauZero (a + b + 1)`. -/
theorem c_le_tauZero_of_isAntimagic_doubleStar {a b c : ℕ}
    (h : (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic) :
    (c : ℤ) ≤ tauZero (a + b + 1) := by
  rw [tauZero_def, le_sub_iff_add_le, Int.le_floor]
  have hr := c_real_le_of_isAntimagic_doubleStar h
  push_cast at hr ⊢; linarith

/-- Real-valued quadratic bound for `tau (SimpleGraph.doubleStar a b)`: if
`(c : WithBot ℤ) ≤ tau (SimpleGraph.doubleStar a b)`, then
`(c : ℝ) ≤ (1 + √2) * ((a + b + 1 : ℝ) - 3/2) - 1`. -/
theorem le_real_bound_of_le_tau_doubleStar {a b c : ℕ}
    (h : ((c : ℤ) : WithBot ℤ) ≤ tau (SimpleGraph.doubleStar a b)) :
    (c : ℝ) ≤ (1 + Real.sqrt 2) * ((a + b + 1 : ℝ) - 3 / 2) - 1 :=
  c_real_le_of_isAntimagic_doubleStar ((le_tau_iff.mp h) c le_rfl)

/-- Numerical evaluation `tauZero 3 = 2`. -/
@[simp] theorem tauZero_three : tauZero 3 = 2 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 4 = 5`. -/
@[simp] theorem tauZero_four : tauZero 4 = 5 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 5 = 7`. -/
@[simp] theorem tauZero_five : tauZero 5 = 7 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 6 = 9`. -/
@[simp] theorem tauZero_six : tauZero 6 = 9 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 7 = 12`. -/
@[simp] theorem tauZero_seven : tauZero 7 = 12 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 8 = 14`. -/
@[simp] theorem tauZero_eight : tauZero 8 = 14 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 9 = 17`. -/
@[simp] theorem tauZero_nine : tauZero 9 = 17 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 10 = 19`. -/
@[simp] theorem tauZero_ten : tauZero 10 = 19 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 11 = 21`. -/
@[simp] theorem tauZero_eleven : tauZero 11 = 21 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 12 = 24`. -/
@[simp] theorem tauZero_twelve : tauZero 12 = 24 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 13 = 26`. -/
@[simp] theorem tauZero_thirteen : tauZero 13 = 26 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 14 = 29`. -/
@[simp] theorem tauZero_fourteen : tauZero 14 = 29 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 15 = 31`. -/
@[simp] theorem tauZero_fifteen : tauZero 15 = 31 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 16 = 34`. -/
@[simp] theorem tauZero_sixteen : tauZero 16 = 34 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 17 = 36`. -/
@[simp] theorem tauZero_seventeen : tauZero 17 = 36 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 18 = 38`. -/
@[simp] theorem tauZero_eighteen : tauZero 18 = 38 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 19 = 41`. -/
@[simp] theorem tauZero_nineteen : tauZero 19 = 41 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 20 = 43`. -/
@[simp] theorem tauZero_twenty : tauZero 20 = 43 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 21 = 46`. -/
@[simp] theorem tauZero_twentyOne : tauZero 21 = 46 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 22 = 48`. -/
@[simp] theorem tauZero_twentyTwo : tauZero 22 = 48 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 23 = 50`. -/
@[simp] theorem tauZero_twentyThree : tauZero 23 = 50 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 24 = 53`. -/
@[simp] theorem tauZero_twentyFour : tauZero 24 = 53 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 25 = 55`. -/
@[simp] theorem tauZero_twentyFive : tauZero 25 = 55 := tauZero_eq (by norm_num) (by norm_num)
/-- Numerical evaluation `tauZero 26 = 58`. -/
@[simp] theorem tauZero_twentySix : tauZero 26 = 58 := tauZero_eq (by norm_num) (by norm_num)

/-- For `1 ≤ a` and `1 ≤ b`, `0 ≤ doubleStarTauFormula a b`. -/
theorem nonneg_doubleStarTauFormula {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 ≤ doubleStarTauFormula a b := by
  have hm3 : 3 ≤ a + b + 1 := by omega
  have ht0 : 0 ≤ tauZero (a + b + 1) := by
    have := tauZero_mono hm3; rw [tauZero_three] at this; omega
  have htlin : ∀ i : ℕ, 0 ≤ tauLinear (a + b + 1) i := fun i ↦ by rw [tauLinear_def]; omega
  rw [doubleStarTauFormula_def]; dsimp only
  split_ifs <;> exact le_min ht0 (htlin _)

/-- Strict improvement over `beta` for `1 ≤ a ≤ 2` and `16 ≤ a + b + 1`:
`doubleStarTauFormula a b < beta (SimpleGraph.doubleStar a b)`. -/
theorem doubleStarTauFormula_lt_beta_of_le_two {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (hab : a ≤ b) (hm : 16 ≤ a + b + 1) :
    doubleStarTauFormula a b < beta (SimpleGraph.doubleStar a b) := by
  have hb : 1 ≤ b := by omega
  rw [doubleStarTauFormula_of_le_two ha2, beta_doubleStar ha1 hb]
  by_cases hm25 : a + b + 1 ≤ 25
  · interval_cases m_val : a + b + 1 <;>
      simp_all [tauLinear_def]
  · have hm26 : 26 ≤ a + b + 1 := by omega
    have h6 := tauLinear_six_le_tauZero hm26
    have h16 : tauLinear (a + b + 1) 1 < tauLinear (a + b + 1) 6 := by
      rw [tauLinear_def, tauLinear_def]; omega
    rw [min_eq_right (le_trans h16.le h6), min_eq_right h6]; exact h16

/-- For every balanced double star (`1 ≤ a`), `doubleStarTauFormula a a` coincides with
`beta (SimpleGraph.doubleStar a a)`. -/
theorem doubleStarTauFormula_balanced_eq_beta {a : ℕ} (ha : 1 ≤ a) :
    doubleStarTauFormula a a = beta (SimpleGraph.doubleStar a a) := by
  rw [beta_doubleStar ha ha]
  by_cases ha7 : a ≤ 7
  · interval_cases a <;>
      simp [doubleStarTauFormula_def, tauLinear_def]
  · have ha8 : 8 ≤ a := by omega
    exact doubleStarTauFormula_of_eight_le ha8

/-! ### 5. Improved Double-Star Upper Bounds (Lemmas 3 and 4) -/

private lemma doubleStar_center_sum_cases {a b c : ℕ} (ha : 1 ≤ a)
    (h : (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic) :
    (1 ≤ c ∧ (c : ℤ) * (2 * ((a : ℤ) + (b : ℤ) + 1) + 5 * (c : ℤ) + 1) ≤
        2 * (c : ℤ) * (2 * ((a : ℤ) + (b : ℤ) + 1) + 2 * (c : ℤ) + 1) +
          ((a : ℤ) - 1) * (2 * ((a : ℤ) + (b : ℤ) + 1) - (a : ℤ) + 2)) ∨
    (((c : ℤ) + 1) * (2 * ((a : ℤ) + (b : ℤ) + 1) + 5 * (c : ℤ) + 2) ≤
        2 * ((c : ℤ) + 1) * (2 * ((a : ℤ) + (b : ℤ) + 1) + 2 * (c : ℤ) - 1) +
          ((a : ℤ) - 1) * (2 * ((a : ℤ) + (b : ℤ) + 1) - (a : ℤ) - 2)) := by
  classical
  obtain ⟨f, hf_bij, hf_inj⟩ := SimpleGraph.isAntimagic_iff.mp h
  let m := a + b + 1
  let M := m + 2 * c
  have hM : (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet.ncard = M :=
    ncard_edgeSet_doubleStar_unionThreePaths a b c
  let wF := (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
  have hleft_gt_eI : f (doubleStarInternalEdge a b c) < wF (leftCenter a b c) := by
    dsimp [wF]; rw [inducedWeight_leftCenter]
    let i0 : Fin a := ⟨0, by omega⟩
    have hle := Finset.single_le_sum
      (f := fun k : Fin a ↦ f (doubleStarLeftLeafEdge a b c k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
    have h1 := hf_bij.one_le (doubleStarLeftLeafEdge a b c i0)
    omega
  have hleft_gt_M : M < wF (leftCenter a b c) := by
    by_contra hle; push Not at hle
    have hpos : 1 ≤ wF (leftCenter a b c) := by
      have := hf_bij.one_le (doubleStarInternalEdge a b c); omega
    obtain ⟨e, he⟩ := hf_bij.exists_edge_eq hpos (hM ▸ hle)
    obtain ⟨q, rfl⟩ := (doubleStarUnionEdgeEquiv a b c).surjective e
    rcases q with ⟨⟩ | i | j | ⟨i, k⟩
    · rw [doubleStarUnionEdgeEquiv_inl] at he; omega
    · rw [doubleStarUnionEdgeEquiv_leftLeaf] at he
      have := hf_inj ((inducedWeight_leftLeaf a b c f i).trans he); cases this
    · rw [doubleStarUnionEdgeEquiv_rightLeaf] at he
      have := hf_inj ((inducedWeight_rightLeaf a b c f j).trans he); cases this
    · fin_cases k
      · rw [doubleStarUnionEdgeEquiv_threePath] at he
        have := hf_inj ((inducedWeight_threePathLeaf_zero a b c f i).trans he)
        cases this
      · rw [doubleStarUnionEdgeEquiv_threePath] at he
        have := hf_inj ((inducedWeight_threePathLeaf_two a b c f i).trans he)
        cases this
  have htp_eq_or_gt : ∀ i : Fin c,
      wF (threePathCenter a b c i) = f (doubleStarInternalEdge a b c) ∨
      M < wF (threePathCenter a b c i) := by
    intro i
    by_cases hgt : M < wF (threePathCenter a b c i)
    · exact Or.inr hgt
    · left; push Not at hgt
      have hpos : 1 ≤ wF (threePathCenter a b c i) := by
        dsimp [wF]; rw [inducedWeight_threePathCenter]
        have := hf_bij.one_le (doubleStarThreePathEdge a b c i 0); omega
      obtain ⟨e, he⟩ := hf_bij.exists_edge_eq hpos (hM ▸ hgt)
      obtain ⟨q, rfl⟩ := (doubleStarUnionEdgeEquiv a b c).surjective e
      rcases q with ⟨⟩ | i' | j' | ⟨i', k⟩
      · rw [doubleStarUnionEdgeEquiv_inl] at he; exact he.symm
      · exfalso; rw [doubleStarUnionEdgeEquiv_leftLeaf] at he
        have := hf_inj ((inducedWeight_leftLeaf a b c f i').trans he)
        cases this
      · exfalso; rw [doubleStarUnionEdgeEquiv_rightLeaf] at he
        have := hf_inj ((inducedWeight_rightLeaf a b c f j').trans he)
        cases this
      · exfalso
        fin_cases k
        · rw [doubleStarUnionEdgeEquiv_threePath] at he
          have := hf_inj ((inducedWeight_threePathLeaf_zero a b c f i').trans he)
          cases this
        · rw [doubleStarUnionEdgeEquiv_threePath] at he
          have := hf_inj ((inducedWeight_threePathLeaf_two a b c f i').trans he)
          cases this
  let ctrOpt : Option (Fin c) → (Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3)
    | some i => threePathCenter a b c i
    | none => leftCenter a b c
  have hctrOpt_inj : Function.Injective ctrOpt := by
    rintro (_ | i₁) (_ | i₂) heq
    · rfl
    · cases heq
    · cases heq
    · exact congrArg some (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1
  have hwOpt_inj : Function.Injective (fun x : Option (Fin c) ↦ wF (ctrOpt x)) :=
    hf_inj.comp hctrOpt_inj
  let fEdge : (Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin c × Fin 2)) → ℕ :=
    fun q ↦ f (doubleStarUnionEdgeEquiv a b c q)
  have hfEdge_inj : Function.Injective fEdge :=
    hf_bij.injective.comp (doubleStarUnionEdgeEquiv a b c).injective
  have hsubset_bound : ∀ S : Finset (Fin c),
      let CSet : Finset (Option (Fin c)) := insert none (S.image some)
      (∀ x ∈ CSet, M < wF (ctrOpt x)) →
      (S.card + 1) * (2 * M + (S.card + 1) + 1) ≤
        (2 * S.card + a + 1) * (2 * M - (2 * S.card + a + 1) + 1) := by
    intro S CSet hC_gt
    have hC_card : CSet.card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective _)]
    let WSet : Finset ℕ := CSet.image (fun x ↦ wF (ctrOpt x))
    have hW_card : WSet.card = S.card + 1 := by
      rw [Finset.card_image_of_injective _ hwOpt_inj, hC_card]
    have hW_lb : (S.card + 1) * (2 * M + (S.card + 1) + 1) ≤
        2 * ∑ x ∈ CSet, wF (ctrOpt x) := by
      have h1 := two_mul_sum_ge_of_gt M (W := WSet) fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hC_gt x hx
      rwa [hW_card, Finset.sum_image (fun _ _ _ _ h ↦ hwOpt_inj h)] at h1
    let ASet : Finset (Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin c × Fin 2)) :=
      Finset.univ.image fun k : Fin a ↦ .inr (.inl k)
    let PSet : Finset (Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin c × Fin 2)) :=
      (S ×ˢ (Finset.univ : Finset (Fin 2))).image fun p ↦ .inr (.inr (.inr p))
    let QSet : Finset (Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin c × Fin 2)) :=
      insert (.inl ()) (ASet ∪ PSet)
    have hdisj_AP : Disjoint ASet PSet := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hq2
      simp at h2
    have hnotMem : (Sum.inl () : Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin c × Fin 2)) ∉ ASet ∪ PSet := by
      simp [ASet, PSet]
    have hQ_card : QSet.card = 2 * S.card + a + 1 := by
      rw [Finset.card_insert_of_notMem hnotMem, Finset.card_union_of_disjoint hdisj_AP,
        Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
        Finset.card_image_of_injective _ (fun _ _ h ↦
          Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))),
        Finset.card_univ, Fintype.card_fin, Finset.card_product, Finset.card_univ,
        Fintype.card_fin]
      omega
    have hQ_sum : ∑ q ∈ QSet, fEdge q = ∑ x ∈ CSet, wF (ctrOpt x) := by
      rw [Finset.sum_insert hnotMem, Finset.sum_union hdisj_AP,
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))),
        Finset.sum_product]
      have hleft_eq : fEdge (.inl ()) + ∑ k : Fin a, fEdge (.inr (.inl k)) =
          wF (leftCenter a b c) := by
        dsimp [fEdge, wF]; rw [inducedWeight_leftCenter, doubleStarUnionEdgeEquiv_inl]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ congrArg f (doubleStarUnionEdgeEquiv_leftLeaf a b c k)
      have htp_eq : ∑ i ∈ S, ∑ r : Fin 2, fEdge (.inr (.inr (.inr (i, r)))) =
          ∑ i ∈ S, wF (threePathCenter a b c i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]; dsimp [fEdge, wF]
        rw [doubleStarUnionEdgeEquiv_threePath, doubleStarUnionEdgeEquiv_threePath,
          inducedWeight_threePathCenter]
      rw [← add_assoc, hleft_eq, htp_eq, Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    let LSet : Finset ℕ := QSet.image fEdge
    have hL_card : LSet.card = 2 * S.card + a + 1 := by
      rw [Finset.card_image_of_injective _ hfEdge_inj, hQ_card]
    have hL_sum : ∑ y ∈ LSet, y = ∑ x ∈ CSet, wF (ctrOpt x) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hfEdge_inj h), hQ_sum]
    have hL_sub : LSet ⊆ Finset.Icc 1 M := fun y hy ↦ by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_Icc.mpr ⟨hf_bij.one_le _, hM ▸ hf_bij.le_ncard_edgeSet _⟩
    have hL_ub := two_mul_sum_le_of_subset_Icc hL_sub
    rw [hL_card, hL_sum] at hL_ub
    exact le_trans hW_lb hL_ub
  by_cases hex : ∃ i₀ : Fin c, wF (threePathCenter a b c i₀) = f (doubleStarInternalEdge a b c)
  · left
    obtain ⟨i₀, hi₀⟩ := hex
    have hc_pos : 1 ≤ c := Fin.pos i₀
    refine ⟨hc_pos, ?_⟩
    let S : Finset (Fin c) := Finset.univ.erase i₀
    have hS_card : S.card = c - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hcomb := hsubset_bound S fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hleft_gt_M
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
        obtain ⟨hne, _⟩ := Finset.mem_erase.mp hi
        rcases htp_eq_or_gt i with heq | hgt
        · exact absurd (Option.some.inj (hwOpt_inj (heq.trans hi₀.symm))) hne
        · exact hgt
    have hc1 : S.card + 1 = c := by omega
    have hc2 : 2 * S.card + a + 1 = 2 * c + a - 1 := by omega
    rw [hc1, hc2] at hcomb
    have hk_le_2M : 2 * c + a - 1 ≤ 2 * M := by dsimp [M, m]; omega
    have h1_le : 1 ≤ 2 * c + a := by omega
    have hz : (c : ℤ) * (2 * (M : ℤ) + (c : ℤ) + 1) ≤
        (2 * (c : ℤ) + (a : ℤ) - 1) * (2 * (M : ℤ) - (2 * (c : ℤ) + (a : ℤ) - 1) + 1) := by
      have h1 : (((c * (2 * M + c + 1)) : ℕ) : ℤ) ≤
          ((((2 * c + a - 1) * (2 * M - (2 * c + a - 1) + 1)) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hcomb
      push_cast [Int.ofNat_sub hk_le_2M, Int.ofNat_sub h1_le] at h1; linarith
    have hM_z : (M : ℤ) = (a : ℤ) + (b : ℤ) + 1 + 2 * (c : ℤ) := by dsimp [M, m]
    rw [hM_z] at hz; linarith
  · right
    have hcomb := hsubset_bound Finset.univ fun x _ ↦ by
      rcases x with _ | i
      · exact hleft_gt_M
      · exact (htp_eq_or_gt i).resolve_left fun h1 ↦ hex ⟨i, h1⟩
    rw [Finset.card_univ, Fintype.card_fin] at hcomb
    have hk_le_2M : 2 * c + a + 1 ≤ 2 * M := by dsimp [M, m]; omega
    have hz : ((c : ℤ) + 1) * (2 * (M : ℤ) + (c : ℤ) + 2) ≤
        (2 * (c : ℤ) + (a : ℤ) + 1) * (2 * (M : ℤ) - (2 * (c : ℤ) + (a : ℤ) + 1) + 1) := by
      have h1 : ((((c + 1) * (2 * M + (c + 1) + 1)) : ℕ) : ℤ) ≤
          ((((2 * c + a + 1) * (2 * M - (2 * c + a + 1) + 1)) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hcomb
      push_cast [Int.ofNat_sub hk_le_2M] at h1; linarith
    have hM_z : (M : ℤ) = (a : ℤ) + (b : ℤ) + 1 + 2 * (c : ℤ) := by dsimp [M, m]
    rw [hM_z] at hz; linarith

/-- **Improved upper bound for $S_{1,b} + c P_3$**: if
`unionThreePaths (SimpleGraph.doubleStar 1 b) c` is antimagic, then `c ≤ 2 * (1 + b + 1) + 1`. -/
theorem c_le_two_mul_add_one_of_isAntimagic_doubleStar_one {b c : ℕ}
    (h : (unionThreePaths (SimpleGraph.doubleStar 1 b) c).IsAntimagic) :
    c ≤ 2 * (1 + b + 1) + 1 := by
  rcases doubleStar_center_sum_cases (a := 1) le_rfl h with ⟨hc1, h1⟩ | h2
  · have hc_z : 1 ≤ (c : ℤ) := by exact_mod_cast hc1
    rw [Nat.cast_one] at h1
    have hlin : (c : ℤ) ≤ 2 * (1 + (b : ℤ) + 1) + 1 := by nlinarith
    omega
  · rw [Nat.cast_one] at h2
    have hc_z : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg c
    have hlin : (c : ℤ) ≤ 2 * (1 + (b : ℤ) + 1) - 4 := by nlinarith
    omega

/-- **General $a \ge 2$ linear upper bound for $S_{a,b} + c P_3$**: for every `2 ≤ a`, if
`unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic, then
`c ≤ 2 * (a + b + 1) + a - 1`. -/
theorem c_le_two_mul_add_sub_one_of_two_le_doubleStar {a b c : ℕ} (ha2 : 2 ≤ a)
    (h : (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic) :
    c ≤ 2 * (a + b + 1) + a - 1 := by
  have ha1 : 1 ≤ a := by omega
  by_contra hgt
  have hc_ge : 2 * (a + b + 1) + a ≤ c := by omega
  have hc_ge_z : 2 * ((a : ℤ) + (b : ℤ) + 1) + (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc_ge
  have ha2_z : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha2
  have hb_z : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
  rcases doubleStar_center_sum_cases ha1 h with ⟨_, h1⟩ | h2 <;> nlinarith

/-- **Improved upper bound for $S_{a,b} + c P_3$ with $2 \le a \le 6$**: if `2 ≤ a`, `a ≤ 6`,
and `unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic, then
`c ≤ 2 * (a + b + 1) + a - 1`. -/
theorem c_le_two_mul_add_sub_one_of_isAntimagic_doubleStar {a b c : ℕ}
    (ha2 : 2 ≤ a) (ha6 : a ≤ 6)
    (h : (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic) :
    c ≤ 2 * (a + b + 1) + a - 1 := by
  interval_cases a <;> exact c_le_two_mul_add_sub_one_of_two_le_doubleStar (by decide) h

/-- **Improved upper bound for $S_{7,b} + c P_3$ with $b \le 21$**: if `b ≤ 21` and
`unionThreePaths (SimpleGraph.doubleStar 7 b) c` is antimagic, then
`c ≤ 2 * (7 + b + 1) + 5`. -/
theorem c_le_two_mul_add_five_of_isAntimagic_doubleStar_seven {b c : ℕ}
    (hb : b ≤ 21)
    (h : (unionThreePaths (SimpleGraph.doubleStar 7 b) c).IsAntimagic) :
    c ≤ 2 * (7 + b + 1) + 5 := by
  by_contra hgt
  have hc_ge : 2 * (7 + b + 1) + 6 ≤ c := by omega
  have hc_ge_z : 2 * (7 + (b : ℤ) + 1) + 6 ≤ (c : ℤ) := by exact_mod_cast hc_ge
  have hb21_z : (b : ℤ) ≤ 21 := by exact_mod_cast hb
  have hb0_z : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
  rcases doubleStar_center_sum_cases (a := 7) (by decide) h with ⟨_, h1⟩ | h2 <;>
    (norm_num at *; nlinarith)

/-- **Combined exact upper bound for $S_{a,b} + c P_3$**: for `1 ≤ a` and `a ≤ b`, if
`unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic, then
`(c : ℤ) ≤ doubleStarTauFormula a b`. -/
theorem c_le_doubleStarTauFormula_of_isAntimagic {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b)
    (h : (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic) :
    (c : ℤ) ≤ doubleStarTauFormula a b := by
  have hb : 1 ≤ b := by omega
  have htau0 : (c : ℤ) ≤ tauZero (a + b + 1) := c_le_tauZero_of_isAntimagic_doubleStar h
  by_cases ha1 : a = 1
  · subst ha1
    rw [doubleStarTauFormula_of_le_two (by decide), le_min_iff]
    refine ⟨htau0, ?_⟩
    have hc1 := c_le_two_mul_add_one_of_isAntimagic_doubleStar_one h
    rw [tauLinear_def]; omega
  · have ha2 : 2 ≤ a := by omega
    by_cases ha6 : a ≤ 6
    · rw [doubleStarTauFormula_of_two_le_le_six ha2 ha6, le_min_iff]
      refine ⟨htau0, ?_⟩
      have hca := c_le_two_mul_add_sub_one_of_isAntimagic_doubleStar ha2 ha6 h
      rw [tauLinear_def]; omega
    · by_cases h7 : a = 7 ∧ b ≤ 21
      · rcases h7 with ⟨rfl, hb21⟩
        rw [doubleStarTauFormula_of_eq_seven_le hb21, le_min_iff]
        refine ⟨htau0, ?_⟩
        have hc7 := c_le_two_mul_add_five_of_isAntimagic_doubleStar_seven hb21 h
        rw [tauLinear_def]; omega
      · have hlin := c_le_linear_bound_of_isAntimagic h
        rw [ncard_edgeSet_doubleStar a b, internalEdgeCount_doubleStar ha hb,
          threePathComponentCount_doubleStar ha hb] at hlin
        have hform : doubleStarTauFormula a b =
            min (tauZero (a + b + 1)) (tauLinear (a + b + 1) 6) := by
          by_cases ha7 : a = 7
          · subst ha7; exact doubleStarTauFormula_of_eq_seven_ge (by omega)
          · exact doubleStarTauFormula_of_eight_le (by omega)
        rw [hform, le_min_iff, tauLinear_def]
        exact ⟨htau0, by omega⟩

/-- **Combined upper bound on $\tau(S_{a,b})$**: for `1 ≤ a` and `a ≤ b`,
`tau (SimpleGraph.doubleStar a b) ≤ doubleStarTauFormula a b`. -/
theorem tau_doubleStar_le_doubleStarTauFormula {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    tau (SimpleGraph.doubleStar a b) ≤ (doubleStarTauFormula a b : WithBot ℤ) :=
  tau_le_of_isAntimagic_bound fun _ ↦ c_le_doubleStarTauFormula_of_isAntimagic ha hab

end Papers.arxiv_2503_15296

end
