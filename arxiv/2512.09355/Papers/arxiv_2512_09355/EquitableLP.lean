module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Papers.arxiv_2512_09355.BipartiteWL

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum-Norm LP Optimal Solutions and Equitable Partition Invariance

This module proves that unanchored bipartite 1-WL equivalence preserves the LP optimal value and
the canonical minimum-`ℓ₂`-norm optimal LP solution on matching variable color classes, and that
variable-anchored bipartite 1-WL equivalence preserves strong branching gains and scores:

1. **Minimum-`ℓ₂`-norm LP optimal solution**: `lpOptEuclideanSet`, `minNormOptSol`, existence and
   uniqueness via Hilbert projection onto the closed convex set of optimal LP solutions.
2. **Equitable partition averaging & LP invariance**: `lpOptVal_eq_of_bipartiteWL_eq` and
   `minNormOptSol_eq_of_bipartiteWL_eq`.
3. **Strong branching invariance under anchored 1-WL**: `sbScore_eq_of_anchoredWL_eq`.

## Source correspondence

Supports the proofs of `thm:obj` (`main.tex:357-363`), `thm:sol` (`main.tex:365-374`),
repaired `lemma:bridging` (`main.tex:331-353`), and `thm:main` (`main.tex:321-327`).
-/

public section

namespace Papers.arxiv_2512_09355

open scoped Matrix

/-! ### Minimum-`ℓ₂`-Norm Optimal LP Solution -/

/-- Canonical set of optimal LP solutions in `EuclideanSpace ℝ (Fin n)`. -/
def lpOptEuclideanSet {m n : ℕ} (P : StandardMILP m n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | P.IsLPOptimal v.ofLp}

private lemma sum_sq_eq_norm_sq_toLp {n : ℕ} (x : Fin n → ℝ) :
    ∑ j : Fin n, (x j) ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private lemma lpOptEuclideanSet_eq_inter {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) :
    lpOptEuclideanSet P =
      (WithLp.ofLp ⁻¹' P.lpFeasibleSet) ∩
        {v : EuclideanSpace ℝ (Fin n) | P.c ⬝ᵥ v.ofLp = P.lpOptVal.toReal} := by
  ext v
  simp only [lpOptEuclideanSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    StandardMILP.mem_lpFeasibleSet_iff, StandardMILP.isLPOptimal_iff_dotProduct_eq_lpOptVal]
  constructor
  · rintro ⟨hv, hval⟩
    exact ⟨hv, by rw [← hval, EReal.toReal_coe]⟩
  · rintro ⟨hv, hval⟩
    refine ⟨hv, ?_⟩
    rw [hval, EReal.coe_toReal hfin.1 hfin.2]

private lemma isClosed_lpOptEuclideanSet {m n : ℕ} (P : StandardMILP m n) :
    IsClosed (lpOptEuclideanSet P) := by
  by_cases hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥
  · rw [lpOptEuclideanSet_eq_inter hfin]
    refine (P.isClosed_lpFeasibleSet.preimage (PiLp.continuous_ofLp 2 fun _ ↦ ℝ)).inter ?_
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ P.c ⬝ᵥ v.ofLp := by
      unfold dotProduct
      have hof := PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ
      fun_prop
    exact isClosed_eq hcont continuous_const
  · have hempty : lpOptEuclideanSet P = ∅ := by
      ext v
      simp only [lpOptEuclideanSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hv
      have hval := StandardMILP.lpOptVal_eq_coe_of_isLPOptimal hv
      exact hfin ⟨by simp [hval], by simp [hval]⟩
    rw [hempty]
    exact isClosed_empty

private lemma convex_lpOptEuclideanSet {m n : ℕ} (P : StandardMILP m n) :
    Convex ℝ (lpOptEuclideanSet P) := by
  by_cases hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥
  · intro x hx y hy a b ha hb hab
    rw [lpOptEuclideanSet_eq_inter hfin] at hx hy ⊢
    refine ⟨?_, ?_⟩
    · have hconv := P.convex_lpFeasibleSet hx.1 hy.1 ha hb hab
      simpa using hconv
    · have hx' : P.c ⬝ᵥ x.ofLp = P.lpOptVal.toReal := hx.2
      have hy' : P.c ⬝ᵥ y.ofLp = P.lpOptVal.toReal := hy.2
      simp only [Set.mem_ofPred_eq]
      change P.c ⬝ᵥ (a • x.ofLp + b • y.ofLp) = P.lpOptVal.toReal
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hx', hy']
      calc a * P.lpOptVal.toReal + b * P.lpOptVal.toReal
          = (a + b) * P.lpOptVal.toReal := by ring
        _ = P.lpOptVal.toReal := by rw [hab, one_mul]
  · have hempty : lpOptEuclideanSet P = ∅ := by
      ext v
      simp only [lpOptEuclideanSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hv
      have hval := StandardMILP.lpOptVal_eq_coe_of_isLPOptimal hv
      exact hfin ⟨by simp [hval], by simp [hval]⟩
    rw [hempty]
    exact convex_empty

private lemma exists_unique_minNormOptEuclidean {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) :
    ∃! v : EuclideanSpace ℝ (Fin n),
      P.IsLPOptimal v.ofLp ∧
        ∀ w : EuclideanSpace ℝ (Fin n), P.IsLPOptimal w.ofLp → ‖v‖ ≤ ‖w‖ := by
  obtain ⟨x₀, hx₀⟩ := P.exists_isLPOptimal_of_finite_lpOptVal hfin
  have hne : (lpOptEuclideanSet P).Nonempty := ⟨WithLp.toLp 2 x₀, by simpa [lpOptEuclideanSet]⟩
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isClosed_lpOptEuclideanSet P).isComplete (convex_lpOptEuclideanSet P) 0
  have hv_le : ∀ w : EuclideanSpace ℝ (Fin n), P.IsLPOptimal w.ofLp → ‖v‖ ≤ ‖w‖ := by
    intro w hw
    have hbdd : BddBelow (Set.range fun u : lpOptEuclideanSet P ↦
        ‖(0 : EuclideanSpace ℝ (Fin n)) - (u : EuclideanSpace ℝ (Fin n))‖) :=
      ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
    have hle := ciInf_le hbdd (⟨w, hw⟩ : lpOptEuclideanSet P)
    calc ‖v‖ = ‖(0 : EuclideanSpace ℝ (Fin n)) - v‖ := by simp
      _ = ⨅ u : lpOptEuclideanSet P,
            ‖(0 : EuclideanSpace ℝ (Fin n)) - (u : EuclideanSpace ℝ (Fin n))‖ := hmin
      _ ≤ ‖(0 : EuclideanSpace ℝ (Fin n)) - w‖ := hle
      _ = ‖w‖ := by simp
  refine ⟨v, ⟨hv, hv_le⟩, fun w ⟨hw, hw_le⟩ ↦ ?_⟩
  have hnorm : ‖w‖ = ‖v‖ := le_antisymm (hw_le v hv) (hv_le w hw)
  have hmid : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w ∈ lpOptEuclideanSet P :=
    convex_lpOptEuclideanSet P hv hw (by positivity) (by positivity) (by norm_num)
  have hle_mid : ‖v‖ ≤ ‖(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w‖ := hv_le _ hmid
  have hpar := parallelogram_law_with_norm_mul ℝ v w
  have hmid2 : ‖v + w‖ = 2 * ‖(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w‖ := by
    rw [← smul_add]
    calc ‖v + w‖ = ‖(2 : ℝ) • ((1 / 2 : ℝ) • (v + w))‖ := by rw [smul_smul]; norm_num
      _ = 2 * ‖(1 / 2 : ℝ) • (v + w)‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsq_mid : 4 * ‖v‖ * ‖v‖ ≤ ‖v + w‖ * ‖v + w‖ := by
    nlinarith [hle_mid, hmid2, norm_nonneg v]
  rw [hnorm] at hpar
  have hsq_zero : ‖v - w‖ * ‖v - w‖ ≤ 0 := by
    linarith [hpar, hsq_mid]
  have h0 : ‖v - w‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (v - w), hsq_zero]) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- Canonical minimum-`ℓ₂`-norm optimal LP solution (`0` if the LP has no finite optimum). -/
noncomputable def minNormOptSol {m n : ℕ} (P : StandardMILP m n) : Fin n → ℝ :=
  if hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥ then
    (Classical.choose (exists_unique_minNormOptEuclidean hfin)).ofLp
  else 0

lemma minNormOptSol_isLPOptimal {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) :
    P.IsLPOptimal (minNormOptSol P) := by
  unfold minNormOptSol
  rw [dite_eq_left hfin]
  exact (Classical.choose_spec (exists_unique_minNormOptEuclidean hfin)).1.1

lemma minNormOptSol_sum_sq_le {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) {x : Fin n → ℝ} (hx : P.IsLPOptimal x) :
    ∑ j : Fin n, (minNormOptSol P j) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 := by
  unfold minNormOptSol
  rw [dite_eq_left hfin]
  set v := Classical.choose (exists_unique_minNormOptEuclidean hfin)
  have hle : ‖v‖ ≤ ‖WithLp.toLp 2 x‖ :=
    (Classical.choose_spec (exists_unique_minNormOptEuclidean hfin)).1.2 (WithLp.toLp 2 x) hx
  have hsq : ‖v‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
    nlinarith [hle, norm_nonneg v]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [sum_sq_eq_norm_sq_toLp] using hsq

lemma eq_minNormOptSol_of_sum_sq_le {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) {x : Fin n → ℝ} (hx : P.IsLPOptimal x)
    (hsq : ∑ j : Fin n, (x j) ^ 2 ≤ ∑ j : Fin n, (minNormOptSol P j) ^ 2) :
    x = minNormOptSol P := by
  unfold minNormOptSol at hsq ⊢
  rw [dite_eq_left hfin] at hsq ⊢
  set v := Classical.choose (exists_unique_minNormOptEuclidean hfin)
  have hv := Classical.choose_spec (exists_unique_minNormOptEuclidean hfin)
  have hnorm_le : ‖WithLp.toLp 2 x‖ ≤ ‖v‖ := by
    have h1 : ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sum_sq_eq_norm_sq_toLp, EuclideanSpace.norm_sq_eq]
      simpa using hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 x), norm_nonneg v, h1]
  have huniq := hv.2 (WithLp.toLp 2 x) ⟨hx, fun w hw ↦ hnorm_le.trans (hv.1.2 w hw)⟩
  exact congrArg WithLp.ofLp huniq

/-! ### Equitable Partition Averaging and LP Invariance -/

private noncomputable def consClass {m n : ℕ} (P : StandardMILP m n) (p : ℕ)
    (α : BipartiteColor p) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ bipartiteConsColor P p i = α

private noncomputable def varClass {m n : ℕ} (P : StandardMILP m n) (p : ℕ)
    (β : BipartiteColor p) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ bipartiteVarColor P p j = β

private lemma card_filter_eq_count_map {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (b : β) :
    (s.filter fun a ↦ f a = b).card = (s.val.map f).count b := by
  rw [Finset.card_def, Finset.filter_val]
  induction s.val using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.filter_cons, Multiset.map_cons, Multiset.count_cons]
    by_cases h : f a = b
    · rw [ite_eq_left h, ite_eq_left h.symm, Multiset.singleton_add, Multiset.card_cons, ih]
    · rw [ite_eq_right h, ite_eq_right (fun he ↦ h he.symm), zero_add, add_zero, ih]

private lemma card_consClass_eq_count {m n : ℕ} (P : StandardMILP m n) (p : ℕ)
    (α : BipartiteColor p) :
    (consClass P p α).card = (bipartiteConsMultiset P p).count α := by
  rw [bipartiteConsMultiset_def]
  unfold consClass
  exact card_filter_eq_count_map Finset.univ (bipartiteConsColor P p) α

private lemma card_varClass_eq_count {m n : ℕ} (P : StandardMILP m n) (p : ℕ)
    (β : BipartiteColor p) :
    (varClass P p β).card = (bipartiteVarMultiset P p).count β := by
  rw [bipartiteVarMultiset_def]
  unfold varClass
  exact card_filter_eq_count_map Finset.univ (bipartiteVarColor P p) β

private lemma sum_varClass_eq_filter_nbrs {m n : ℕ} (P : StandardMILP m n) (p : ℕ)
    (i : Fin m) (β : BipartiteColor p) :
    ∑ j ∈ varClass P p β, P.A i j =
      (((P.varNeighbors i).val.map fun j ↦ (bipartiteVarColor P p j, P.A i j)).filter
        (fun e ↦ e.1 = β) |>.map Prod.snd).sum := by
  classical
  have hsub :
      ∑ j ∈ varClass P p β, P.A i j =
        ∑ j ∈ (P.varNeighbors i).filter fun j ↦ bipartiteVarColor P p j = β, P.A i j := by
    have hs1 : ∑ j ∈ varClass P p β, P.A i j =
        ∑ j : Fin n, if bipartiteVarColor P p j = β then P.A i j else 0 := by
      unfold varClass
      rw [Finset.sum_filter]
    have hs2 :
        ∑ j ∈ (P.varNeighbors i).filter fun j ↦ bipartiteVarColor P p j = β, P.A i j =
          ∑ j : Fin n,
            if j ∈ P.varNeighbors i ∧ bipartiteVarColor P p j = β then P.A i j else 0 := by
      rw [← Finset.sum_filter (s := Finset.univ)]
      congr 1
      ext j
      simp [and_comm]
    rw [hs1, hs2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hA : P.A i j = 0
    · simp [hA]
    · have hj : j ∈ P.varNeighbors i := (StandardMILP.mem_varNeighbors_iff P i j).mpr hA
      simp [hj]
  rw [hsub, Finset.sum_eq_multiset_sum, Finset.filter_val]
  simp only [Multiset.filter_map, Function.comp_def, Multiset.map_map]

private lemma sum_consClass_eq_filter_nbrs {m n : ℕ} (P : StandardMILP m n) (p : ℕ)
    (j : Fin n) (α : BipartiteColor p) :
    ∑ i ∈ consClass P p α, P.A i j =
      (((P.consNeighbors j).val.map fun i ↦ (bipartiteConsColor P p i, P.A i j)).filter
        (fun e ↦ e.1 = α) |>.map Prod.snd).sum := by
  classical
  have hsub :
      ∑ i ∈ consClass P p α, P.A i j =
        ∑ i ∈ (P.consNeighbors j).filter fun i ↦ bipartiteConsColor P p i = α, P.A i j := by
    have hs1 : ∑ i ∈ consClass P p α, P.A i j =
        ∑ i : Fin m, if bipartiteConsColor P p i = α then P.A i j else 0 := by
      unfold consClass
      rw [Finset.sum_filter]
    have hs2 :
        ∑ i ∈ (P.consNeighbors j).filter fun i ↦ bipartiteConsColor P p i = α, P.A i j =
          ∑ i : Fin m,
            if i ∈ P.consNeighbors j ∧ bipartiteConsColor P p i = α then P.A i j else 0 := by
      rw [← Finset.sum_filter (s := Finset.univ)]
      congr 1
      ext i
      simp [and_comm]
    rw [hs1, hs2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hA : P.A i j = 0
    · simp [hA]
    · have hi : i ∈ P.consNeighbors j := (StandardMILP.mem_consNeighbors_iff P j i).mpr hA
      simp [hi]
  rw [hsub, Finset.sum_eq_multiset_sum, Finset.filter_val]
  simp only [Multiset.filter_map, Function.comp_def, Multiset.map_map]

private lemma cons_b_eq_of_color_eq {m₁ n₁ m₂ n₂ p : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂} {i₁ : Fin m₁} {i₂ : Fin m₂}
    (h : bipartiteConsColor P₁ p i₁ = bipartiteConsColor P₂ p i₂) : P₁.b i₁ = P₂.b i₂ := by
  have h0 := congrArg (bipartiteColorTrunc (Nat.zero_le p)) h
  rw [bipartiteColorTrunc_cons, bipartiteColorTrunc_cons, bipartiteConsColor_zero,
    bipartiteConsColor_zero] at h0
  injection h0 with hf
  simpa using congrFun hf 0

private lemma var_data_eq_of_color_eq {m₁ n₁ m₂ n₂ p : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂} {j₁ : Fin n₁} {j₂ : Fin n₂}
    (h : bipartiteVarColor P₁ p j₁ = bipartiteVarColor P₂ p j₂) :
    P₁.c j₁ = P₂.c j₂ ∧ P₁.l j₁ = P₂.l j₂ ∧ P₁.u j₁ = P₂.u j₂ := by
  have h0 := congrArg (bipartiteColorTrunc (Nat.zero_le p)) h
  rw [bipartiteColorTrunc_var, bipartiteColorTrunc_var, bipartiteVarColor_zero,
    bipartiteVarColor_zero] at h0
  injection h0 with hf
  have hdata := (varFeatureVec_eq_iff P₁ P₂ j₁ j₂).mp hf
  exact ⟨hdata.1, hdata.2.1, hdata.2.2.1⟩

private noncomputable def transferVec {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (L : ℕ)
    (x₁ : Fin n₁ → ℝ) : Fin n₂ → ℝ :=
  fun j₂ ↦
    let β := bipartiteVarColor P₂ L j₂
    (∑ j₁ ∈ varClass P₁ L β, x₁ j₁) / ((varClass P₁ L β).card : ℝ)

private lemma bipartiteVarColor_mem_image_of_multiset_eq {m₁ n₁ m₂ n₂ L : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
    (hv : bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L) (j₁ : Fin n₁) :
    bipartiteVarColor P₁ L j₁ ∈ Finset.univ.image (bipartiteVarColor P₂ L) := by
  have hcnt : 0 < (bipartiteVarMultiset P₁ L).count (bipartiteVarColor P₁ L j₁) := by
    rw [← card_varClass_eq_count]
    exact Finset.card_pos.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [hv, ← card_varClass_eq_count] at hcnt
  obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp hcnt
  exact Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, (Finset.mem_filter.mp hj₂).2⟩

private lemma isLPFeasible_transferVec {m₁ n₁ m₂ n₂ L : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
    (hstab : ∀ u v, pairBipartiteColor P₁ P₂ L u = pairBipartiteColor P₁ P₂ L v →
      pairBipartiteColor P₁ P₂ (L + 1) u = pairBipartiteColor P₁ P₂ (L + 1) v)
    (hc : bipartiteConsMultiset P₁ L = bipartiteConsMultiset P₂ L)
    (hv : bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L)
    {x₁ : Fin n₁ → ℝ} (hx₁ : P₁.IsLPFeasible x₁) :
    P₂.IsLPFeasible (transferVec P₁ P₂ L x₁) := by
  classical
  rw [StandardMILP.isLPFeasible_iff] at hx₁ ⊢
  have hcard_cons : ∀ α, (consClass P₁ L α).card = (consClass P₂ L α).card := fun α ↦ by
    rw [card_consClass_eq_count, card_consClass_eq_count, hc]
  have hcard_var : ∀ β, (varClass P₁ L β).card = (varClass P₂ L β).card := fun β ↦ by
    rw [card_varClass_eq_count, card_varClass_eq_count, hv]
  have hrow_eq : ∀ {i₁ : Fin m₁} {i₂ : Fin m₂},
      bipartiteConsColor P₁ L i₁ = bipartiteConsColor P₂ L i₂ →
      ∀ β, ∑ j₁ ∈ varClass P₁ L β, P₁.A i₁ j₁ = ∑ j₂ ∈ varClass P₂ L β, P₂.A i₂ j₂ := by
    intro i₁ i₂ hi β
    have hsucc : bipartiteConsColor P₁ (L + 1) i₁ = bipartiteConsColor P₂ (L + 1) i₂ := by
      simpa using hstab (.inl (.inl i₁)) (.inr (.inl i₂)) (by simpa using hi)
    simp only [bipartiteConsColor_succ] at hsucc
    have ⟨_, hms⟩ := Prod.mk.inj hsucc
    rw [sum_varClass_eq_filter_nbrs, sum_varClass_eq_filter_nbrs, hms]
  have hcol_eq_self : ∀ {j₁ j₁' : Fin n₁},
      bipartiteVarColor P₁ L j₁ = bipartiteVarColor P₁ L j₁' →
      ∀ α, ∑ i₁ ∈ consClass P₁ L α, P₁.A i₁ j₁ = ∑ i₁ ∈ consClass P₁ L α, P₁.A i₁ j₁' := by
    intro j₁ j₁' hj α
    have hsucc : bipartiteVarColor P₁ (L + 1) j₁ = bipartiteVarColor P₁ (L + 1) j₁' := by
      simpa using hstab (.inl (.inr j₁)) (.inl (.inr j₁')) (by simpa using hj)
    simp only [bipartiteVarColor_succ] at hsucc
    have ⟨_, hms⟩ := Prod.mk.inj hsucc
    rw [sum_consClass_eq_filter_nbrs, sum_consClass_eq_filter_nbrs, hms]
  let CV : Finset (BipartiteColor L) := Finset.univ.image (bipartiteVarColor P₂ L)
  have hvar_mem_P₁ : ∀ j₂ : Fin n₂, ∃ j₁ : Fin n₁,
      bipartiteVarColor P₁ L j₁ = bipartiteVarColor P₂ L j₂ := by
    intro j₂
    have hcnt : 0 < (bipartiteVarMultiset P₂ L).count (bipartiteVarColor P₂ L j₂) := by
      rw [← card_varClass_eq_count]
      exact Finset.card_pos.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [← hv, ← card_varClass_eq_count] at hcnt
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp hcnt
    exact ⟨j₁, (Finset.mem_filter.mp hj₁).2⟩
  have hcons_mem_P₁ : ∀ i₂ : Fin m₂, ∃ i₁ : Fin m₁,
      bipartiteConsColor P₁ L i₁ = bipartiteConsColor P₂ L i₂ := by
    intro i₂
    have hcnt : 0 < (bipartiteConsMultiset P₂ L).count (bipartiteConsColor P₂ L i₂) := by
      rw [← card_consClass_eq_count]
      exact Finset.card_pos.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [← hc, ← card_consClass_eq_count] at hcnt
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hcnt
    exact ⟨i₁, (Finset.mem_filter.mp hi₁).2⟩
  refine ⟨fun i₂ ↦ ?_, fun j₂ ↦ ?_⟩
  · set α := bipartiteConsColor P₂ L i₂
    obtain ⟨i₁, hi₁⟩ := hcons_mem_P₁ i₂
    have hcard_pos : (0 : ℝ) < (consClass P₁ L α).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
    have hscale :
        ((consClass P₁ L α).card : ℝ) * (P₂.A *ᵥ transferVec P₁ P₂ L x₁) i₂ =
          ∑ i₁' ∈ consClass P₁ L α, (P₁.A *ᵥ x₁) i₁' := by
      have hlhs :
          (P₂.A *ᵥ transferVec P₁ P₂ L x₁) i₂ =
            ∑ β ∈ CV, (∑ j₂ ∈ varClass P₂ L β, P₂.A i₂ j₂) *
              ((∑ j₁ ∈ varClass P₁ L β, x₁ j₁) / ((varClass P₁ L β).card : ℝ)) := by
        rw [Matrix.mulVec, dotProduct]
        have hpart :
            ∑ j₂ : Fin n₂, P₂.A i₂ j₂ * transferVec P₁ P₂ L x₁ j₂ =
              ∑ β ∈ CV, ∑ j₂ ∈ varClass P₂ L β, P₂.A i₂ j₂ * transferVec P₁ P₂ L x₁ j₂ := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := CV)
            (g := bipartiteVarColor P₂ L)
            (fun j₂ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
            (fun j₂ ↦ P₂.A i₂ j₂ * transferVec P₁ P₂ L x₁ j₂)]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          congr 1
        rw [hpart]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hconst :
            ∑ j₂ ∈ varClass P₂ L β, P₂.A i₂ j₂ * transferVec P₁ P₂ L x₁ j₂ =
              ∑ j₂ ∈ varClass P₂ L β, P₂.A i₂ j₂ *
                ((∑ j₁ ∈ varClass P₁ L β, x₁ j₁) / ((varClass P₁ L β).card : ℝ)) := by
          refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
          have hβ : bipartiteVarColor P₂ L j₂ = β := (Finset.mem_filter.mp hj₂).2
          simp only [transferVec, hβ]
        rw [hconst, Finset.sum_mul]
      rw [hlhs, Finset.mul_sum]
      have hlhs2 :
          ∑ β ∈ CV, ((consClass P₁ L α).card : ℝ) *
              ((∑ j₂ ∈ varClass P₂ L β, P₂.A i₂ j₂) *
                ((∑ j₁ ∈ varClass P₁ L β, x₁ j₁) / ((varClass P₁ L β).card : ℝ))) =
            ∑ β ∈ CV, ∑ j₁ ∈ varClass P₁ L β,
              (∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁) * x₁ j₁ := by
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        obtain ⟨j₂₀, _, rfl⟩ := Finset.mem_image.mp hβ
        obtain ⟨j₁₀, hj₁₀⟩ := hvar_mem_P₁ j₂₀
        have hposβ : (varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card ≠ 0 := by
          exact Finset.card_ne_zero.mpr ⟨j₁₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁₀⟩⟩
        have hposβR : ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) ≠ 0 := by
          exact_mod_cast hposβ
        have hdouble :
            ((consClass P₁ L α).card : ℝ) *
                (∑ j₂ ∈ varClass P₂ L (bipartiteVarColor P₂ L j₂₀), P₂.A i₂ j₂) =
              ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) *
                (∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁₀) := by
          rw [← hrow_eq hi₁ (bipartiteVarColor P₂ L j₂₀)]
          have hs1 : ((consClass P₁ L α).card : ℝ) *
              ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), P₁.A i₁ j₁ =
              ∑ i₁' ∈ consClass P₁ L α,
                ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), P₁.A i₁' j₁ := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i₁' hi₁' ↦ ?_
            have hi₁'c : bipartiteConsColor P₁ L i₁' = bipartiteConsColor P₂ L i₂ :=
              (Finset.mem_filter.mp hi₁').2
            simp only [Nat.cast_one, one_mul]
            rw [hrow_eq hi₁ (bipartiteVarColor P₂ L j₂₀), ← hrow_eq hi₁'c]
          have hs2 : ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) *
              ∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁₀ =
              ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀),
                ∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁ := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
            have hj₁c : bipartiteVarColor P₁ L j₁ = bipartiteVarColor P₁ L j₁₀ :=
              ((Finset.mem_filter.mp hj₁).2).trans hj₁₀.symm
            simp only [Nat.cast_one, one_mul, hcol_eq_self hj₁c.symm α]
          rw [hs1, hs2, Finset.sum_comm]
        have hrhs : ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀),
            (∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁) * x₁ j₁ =
            (∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁₀) *
              ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
          have hj₁c : bipartiteVarColor P₁ L j₁ = bipartiteVarColor P₁ L j₁₀ :=
            ((Finset.mem_filter.mp hj₁).2).trans hj₁₀.symm
          rw [hcol_eq_self hj₁c.symm α]
        rw [hrhs]
        calc ((consClass P₁ L α).card : ℝ) *
              ((∑ j₂ ∈ varClass P₂ L (bipartiteVarColor P₂ L j₂₀), P₂.A i₂ j₂) *
                ((∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁) /
                  ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ)))
            = (((consClass P₁ L α).card : ℝ) *
                (∑ j₂ ∈ varClass P₂ L (bipartiteVarColor P₂ L j₂₀), P₂.A i₂ j₂)) *
                ((∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁) /
                  ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ)) := by ring
          _ = (((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) *
                (∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁₀)) *
                ((∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁) /
                  ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ)) := by rw [hdouble]
          _ = (∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁₀) *
                ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁ := by
              field_simp [hposβR]
      rw [hlhs2]
      have hcov₁ : ∀ j₁ ∈ (Finset.univ : Finset (Fin n₁)), bipartiteVarColor P₁ L j₁ ∈ CV :=
        fun j₁ _ ↦ bipartiteVarColor_mem_image_of_multiset_eq hv j₁
      have hpart₁ := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := CV)
        (g := bipartiteVarColor P₁ L) (fun j₁ hj₁ ↦ hcov₁ j₁ hj₁)
        (fun j₁ ↦ (∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁) * x₁ j₁)
      have hfib₁ :
          ∑ β ∈ CV, ∑ j₁ ∈ varClass P₁ L β, (∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁) * x₁ j₁ =
            ∑ j₁ : Fin n₁, (∑ i₁' ∈ consClass P₁ L α, P₁.A i₁' j₁) * x₁ j₁ := by
        simpa [varClass] using hpart₁
      rw [hfib₁]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hle_sum :
        ∑ i₁' ∈ consClass P₁ L α, (P₁.A *ᵥ x₁) i₁' ≤
          ((consClass P₁ L α).card : ℝ) * P₂.b i₂ := by
      calc ∑ i₁' ∈ consClass P₁ L α, (P₁.A *ᵥ x₁) i₁'
          ≤ ∑ i₁' ∈ consClass P₁ L α, P₁.b i₁' :=
        Finset.sum_le_sum fun i₁' _ ↦ hx₁.1 i₁'
        _ = ∑ _i₁' ∈ consClass P₁ L α, P₂.b i₂ := by
          refine Finset.sum_congr rfl fun i₁' hi₁' ↦ ?_
          exact cons_b_eq_of_color_eq (Finset.mem_filter.mp hi₁').2
        _ = ((consClass P₁ L α).card : ℝ) * P₂.b i₂ := by simp
    rw [← hscale] at hle_sum
    exact le_of_mul_le_mul_left hle_sum hcard_pos
  · obtain ⟨j₁₀, hj₁₀⟩ := hvar_mem_P₁ j₂
    set β := bipartiteVarColor P₂ L j₂
    have hcard_pos : (0 : ℝ) < (varClass P₁ L β).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨j₁₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁₀⟩⟩
    constructor
    · cases hlj : P₂.l j₂ with
      | bot => exact bot_le
      | coe r =>
        rw [WithBot.coe_le_coe]
        have hsum_le : ∑ _j₁ ∈ varClass P₁ L β, r ≤ ∑ j₁ ∈ varClass P₁ L β, x₁ j₁ := by
          refine Finset.sum_le_sum fun j₁ hj₁ ↦ ?_
          have hcl := (var_data_eq_of_color_eq (Finset.mem_filter.mp hj₁).2).2.1
          have hxb := (hx₁.2 j₁).1
          rw [hcl, hlj, WithBot.coe_le_coe] at hxb
          exact hxb
        have hsum : ((varClass P₁ L β).card : ℝ) * r ≤ ∑ j₁ ∈ varClass P₁ L β, x₁ j₁ := by
          calc ((varClass P₁ L β).card : ℝ) * r
              = ∑ _j₁ ∈ varClass P₁ L β, r := by simp
            _ ≤ ∑ j₁ ∈ varClass P₁ L β, x₁ j₁ := hsum_le
        change r ≤ (∑ j₁ ∈ varClass P₁ L β, x₁ j₁) / ((varClass P₁ L β).card : ℝ)
        exact (le_div_iff₀ hcard_pos).mpr (by simpa [mul_comm] using hsum)
    · cases huj : P₂.u j₂ with
      | top => exact le_top
      | coe r =>
        rw [WithTop.coe_le_coe]
        have hsum_le : ∑ j₁ ∈ varClass P₁ L β, x₁ j₁ ≤ ∑ _j₁ ∈ varClass P₁ L β, r := by
          refine Finset.sum_le_sum fun j₁ hj₁ ↦ ?_
          have hcu := (var_data_eq_of_color_eq (Finset.mem_filter.mp hj₁).2).2.2
          have hxb := (hx₁.2 j₁).2
          rw [hcu, huj, WithTop.coe_le_coe] at hxb
          exact hxb
        have hsum : ∑ j₁ ∈ varClass P₁ L β, x₁ j₁ ≤ ((varClass P₁ L β).card : ℝ) * r := by
          calc ∑ j₁ ∈ varClass P₁ L β, x₁ j₁
              ≤ ∑ _j₁ ∈ varClass P₁ L β, r := hsum_le
            _ = ((varClass P₁ L β).card : ℝ) * r := by simp
        change (∑ j₁ ∈ varClass P₁ L β, x₁ j₁) / ((varClass P₁ L β).card : ℝ) ≤ r
        exact (div_le_iff₀ hcard_pos).mpr (by simpa [mul_comm] using hsum)

private lemma dotProduct_transferVec {m₁ n₁ m₂ n₂ L : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
    (hv : bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L)
    (x₁ : Fin n₁ → ℝ) :
    P₂.c ⬝ᵥ transferVec P₁ P₂ L x₁ = P₁.c ⬝ᵥ x₁ := by
  classical
  have hcard_var : ∀ β, (varClass P₁ L β).card = (varClass P₂ L β).card := fun β ↦ by
    rw [card_varClass_eq_count, card_varClass_eq_count, hv]
  let CV : Finset (BipartiteColor L) := Finset.univ.image (bipartiteVarColor P₂ L)
  have hcov₁ : ∀ j₁ ∈ (Finset.univ : Finset (Fin n₁)), bipartiteVarColor P₁ L j₁ ∈ CV :=
    fun j₁ _ ↦ bipartiteVarColor_mem_image_of_multiset_eq hv j₁
  rw [dotProduct, dotProduct]
  have hLpart : ∑ j₂ : Fin n₂, P₂.c j₂ * transferVec P₁ P₂ L x₁ j₂ =
      ∑ β ∈ CV, ∑ j₂ ∈ varClass P₂ L β, P₂.c j₂ * transferVec P₁ P₂ L x₁ j₂ := by
    simpa [varClass] using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := CV)
      (g := bipartiteVarColor P₂ L) (fun j₂ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
      (fun j₂ ↦ P₂.c j₂ * transferVec P₁ P₂ L x₁ j₂)).symm
  have hRpart : ∑ j₁ : Fin n₁, P₁.c j₁ * x₁ j₁ =
      ∑ β ∈ CV, ∑ j₁ ∈ varClass P₁ L β, P₁.c j₁ * x₁ j₁ := by
    simpa [varClass] using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := CV)
      (g := bipartiteVarColor P₁ L) (fun j₁ hj₁ ↦ hcov₁ j₁ hj₁)
      (fun j₁ ↦ P₁.c j₁ * x₁ j₁)).symm
  rw [hLpart, hRpart]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  obtain ⟨j₂₀, _, rfl⟩ := Finset.mem_image.mp hβ
  have hcnt : 0 < (bipartiteVarMultiset P₂ L).count (bipartiteVarColor P₂ L j₂₀) := by
    rw [← card_varClass_eq_count]
    exact Finset.card_pos.mpr ⟨j₂₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [← hv, ← card_varClass_eq_count] at hcnt
  have hpos : ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hcnt
  have hL : ∑ j₂ ∈ varClass P₂ L (bipartiteVarColor P₂ L j₂₀),
      P₂.c j₂ * transferVec P₁ P₂ L x₁ j₂ =
      ((varClass P₂ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) *
        (P₂.c j₂₀ * ((∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁) /
          ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ))) := by
    have heq : ∑ j₂ ∈ varClass P₂ L (bipartiteVarColor P₂ L j₂₀),
        P₂.c j₂ * transferVec P₁ P₂ L x₁ j₂ =
        ∑ _j₂ ∈ varClass P₂ L (bipartiteVarColor P₂ L j₂₀),
          P₂.c j₂₀ * ((∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁) /
            ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ)) := by
      refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
      have hj₂c : bipartiteVarColor P₂ L j₂ = bipartiteVarColor P₂ L j₂₀ :=
        (Finset.mem_filter.mp hj₂).2
      have hc2 : P₂.c j₂ = P₂.c j₂₀ := (var_data_eq_of_color_eq hj₂c).1
      simp only [transferVec, hj₂c, hc2]
    rw [heq, Finset.sum_const, nsmul_eq_mul]
  have hR : ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), P₁.c j₁ * x₁ j₁ =
      P₂.c j₂₀ * ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    have hc1 := (var_data_eq_of_color_eq (Finset.mem_filter.mp hj₁).2).1
    rw [hc1]
  rw [hL, hR, ← hcard_var (bipartiteVarColor P₂ L j₂₀)]
  field_simp [hpos]

private lemma sum_sq_transferVec_le {m₁ n₁ m₂ n₂ L : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
    (hv : bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L)
    (x₁ : Fin n₁ → ℝ) :
    ∑ j₂ : Fin n₂, (transferVec P₁ P₂ L x₁ j₂) ^ 2 ≤ ∑ j₁ : Fin n₁, (x₁ j₁) ^ 2 := by
  classical
  have hcard_var : ∀ β, (varClass P₁ L β).card = (varClass P₂ L β).card := fun β ↦ by
    rw [card_varClass_eq_count, card_varClass_eq_count, hv]
  let CV : Finset (BipartiteColor L) := Finset.univ.image (bipartiteVarColor P₂ L)
  have hcov₁ : ∀ j₁ ∈ (Finset.univ : Finset (Fin n₁)), bipartiteVarColor P₁ L j₁ ∈ CV :=
    fun j₁ _ ↦ bipartiteVarColor_mem_image_of_multiset_eq hv j₁
  have hLpart : ∑ j₂ : Fin n₂, (transferVec P₁ P₂ L x₁ j₂) ^ 2 =
      ∑ β ∈ CV, ∑ j₂ ∈ varClass P₂ L β, (transferVec P₁ P₂ L x₁ j₂) ^ 2 := by
    simpa [varClass] using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := CV)
      (g := bipartiteVarColor P₂ L) (fun j₂ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
      (fun j₂ ↦ (transferVec P₁ P₂ L x₁ j₂) ^ 2)).symm
  have hRpart : ∑ j₁ : Fin n₁, (x₁ j₁) ^ 2 =
      ∑ β ∈ CV, ∑ j₁ ∈ varClass P₁ L β, (x₁ j₁) ^ 2 := by
    simpa [varClass] using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := CV)
      (g := bipartiteVarColor P₁ L) (fun j₁ hj₁ ↦ hcov₁ j₁ hj₁)
      (fun j₁ ↦ (x₁ j₁) ^ 2)).symm
  rw [hLpart, hRpart]
  refine Finset.sum_le_sum fun β hβ ↦ ?_
  obtain ⟨j₂₀, _, rfl⟩ := Finset.mem_image.mp hβ
  have hcnt : 0 < (bipartiteVarMultiset P₂ L).count (bipartiteVarColor P₂ L j₂₀) := by
    rw [← card_varClass_eq_count]
    exact Finset.card_pos.mpr ⟨j₂₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [← hv, ← card_varClass_eq_count] at hcnt
  have hpos : (0 : ℝ) < (varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card := by
    exact_mod_cast hcnt
  have hL : ∑ j₂ ∈ varClass P₂ L (bipartiteVarColor P₂ L j₂₀),
      (transferVec P₁ P₂ L x₁ j₂) ^ 2 =
      ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) *
        ((∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁) /
          ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ)) ^ 2 := by
    have heq : ∑ j₂ ∈ varClass P₂ L (bipartiteVarColor P₂ L j₂₀),
        (transferVec P₁ P₂ L x₁ j₂) ^ 2 =
        ∑ _j₂ ∈ varClass P₂ L (bipartiteVarColor P₂ L j₂₀),
          ((∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁) /
            ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
      have hj₂c : bipartiteVarColor P₂ L j₂ = bipartiteVarColor P₂ L j₂₀ :=
        (Finset.mem_filter.mp hj₂).2
      simp only [transferVec, hj₂c]
    rw [heq, Finset.sum_const, nsmul_eq_mul, ← hcard_var (bipartiteVarColor P₂ L j₂₀)]
  rw [hL]
  have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq
    (varClass P₁ L (bipartiteVarColor P₂ L j₂₀)) x₁ (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs_raw
  have hcs : (∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁) ^ 2 ≤
      ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) *
        ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), (x₁ j₁) ^ 2 := by
    simpa [mul_comm] using hcs_raw
  rw [div_pow, ← mul_div_assoc, sq ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ),
    mul_div_mul_left _ _ (ne_of_gt hpos), div_le_iff₀ hpos]
  calc (∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), x₁ j₁) ^ 2
      ≤ ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) *
          ∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), (x₁ j₁) ^ 2 := hcs
    _ = (∑ j₁ ∈ varClass P₁ L (bipartiteVarColor P₂ L j₂₀), (x₁ j₁) ^ 2) *
          ((varClass P₁ L (bipartiteVarColor P₂ L j₂₀)).card : ℝ) := mul_comm _ _

/-- Two MILPs with identical stabilized unanchored bipartite 1-WL color multisets have identical
LP relaxation optimal objective values. -/
theorem lpOptVal_eq_of_bipartiteWL_eq {m₁ n₁ m₂ n₂ L : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
    (hL : m₁ + n₁ + m₂ + n₂ ≤ L)
    (hc : bipartiteConsMultiset P₁ L = bipartiteConsMultiset P₂ L)
    (hv : bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L) :
    P₁.lpOptVal = P₂.lpOptVal := by
  have hle : ∀ {a₁ b₁ a₂ b₂ : ℕ} (Q₁ : StandardMILP a₁ b₁) (Q₂ : StandardMILP a₂ b₂),
      a₁ + b₁ + a₂ + b₂ ≤ L →
      bipartiteConsMultiset Q₁ L = bipartiteConsMultiset Q₂ L →
      bipartiteVarMultiset Q₁ L = bipartiteVarMultiset Q₂ L →
      Q₂.lpOptVal ≤ Q₁.lpOptVal := by
    intro a₁ b₁ a₂ b₂ Q₁ Q₂ hLQ hcQ hvQ
    rw [StandardMILP.lpOptVal_def, StandardMILP.lpOptVal_def, subsetOptVal_def, subsetOptVal_def]
    refine le_sInf ?_
    rintro _ ⟨x₁, hx₁, rfl⟩
    have hx₁' := (StandardMILP.mem_lpFeasibleSet_iff Q₁ x₁).mp hx₁
    refine sInf_le ⟨transferVec Q₁ Q₂ L x₁,
      (StandardMILP.mem_lpFeasibleSet_iff Q₂ _).mpr
        (isLPFeasible_transferVec (pairBipartiteColor_stable_of_le Q₁ Q₂ hLQ) hcQ hvQ hx₁'), ?_⟩
    dsimp only
    rw [dotProduct_transferVec hvQ x₁]
  exact le_antisymm
    (hle P₂ P₁ (by omega) hc.symm hv.symm)
    (hle P₁ P₂ hL hc hv)

/-- Under stabilized unanchored bipartite 1-WL equivalence, matching variable color classes
receive identical coordinates in the minimum-`ℓ₂`-norm LP optimal solution `minNormOptSol`. -/
theorem minNormOptSol_eq_of_bipartiteWL_eq {m₁ n₁ m₂ n₂ L : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
    (hL : m₁ + n₁ + m₂ + n₂ ≤ L)
    (hc : bipartiteConsMultiset P₁ L = bipartiteConsMultiset P₂ L)
    (hv : bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L)
    (hfin₁ : P₁.lpOptVal ≠ ⊤ ∧ P₁.lpOptVal ≠ ⊥)
    {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hcol : bipartiteVarColor P₁ L j₁ = bipartiteVarColor P₂ L j₂) :
    minNormOptSol P₁ j₁ = minNormOptSol P₂ j₂ := by
  have heqVal := lpOptVal_eq_of_bipartiteWL_eq hL hc hv
  have hfin₂ : P₂.lpOptVal ≠ ⊤ ∧ P₂.lpOptVal ≠ ⊥ := by rwa [← heqVal]
  let x₁ := minNormOptSol P₁
  let x₂ := minNormOptSol P₂
  have hx₁_opt : P₁.IsLPOptimal x₁ := minNormOptSol_isLPOptimal hfin₁
  have hx₂_opt : P₂.IsLPOptimal x₂ := minNormOptSol_isLPOptimal hfin₂
  have hx₁_feas : P₁.IsLPFeasible x₁ := ((StandardMILP.isLPOptimal_def P₁ x₁).mp hx₁_opt).1
  have hx₂_feas : P₂.IsLPFeasible x₂ := ((StandardMILP.isLPOptimal_def P₂ x₂).mp hx₂_opt).1
  let y₁₂ := transferVec P₁ P₂ L x₁
  let y₂₁ := transferVec P₂ P₁ L x₂
  have hy₁₂_opt : P₂.IsLPOptimal y₁₂ := by
    rw [StandardMILP.isLPOptimal_iff_dotProduct_eq_lpOptVal]
    refine ⟨isLPFeasible_transferVec (pairBipartiteColor_stable_of_le P₁ P₂ hL) hc hv hx₁_feas,
      ?_⟩
    rw [dotProduct_transferVec hv x₁, ← heqVal]
    exact (StandardMILP.lpOptVal_eq_coe_of_isLPOptimal hx₁_opt).symm
  have hy₂₁_opt : P₁.IsLPOptimal y₂₁ := by
    rw [StandardMILP.isLPOptimal_iff_dotProduct_eq_lpOptVal]
    refine ⟨isLPFeasible_transferVec
      (pairBipartiteColor_stable_of_le P₂ P₁ (by omega)) hc.symm hv.symm hx₂_feas, ?_⟩
    rw [dotProduct_transferVec hv.symm x₂, heqVal]
    exact (StandardMILP.lpOptVal_eq_coe_of_isLPOptimal hx₂_opt).symm
  have hsq₁ : ∑ j, (x₂ j) ^ 2 ≤ ∑ j, (y₁₂ j) ^ 2 := minNormOptSol_sum_sq_le hfin₂ hy₁₂_opt
  have hsq₂ : ∑ j, (y₁₂ j) ^ 2 ≤ ∑ j, (x₁ j) ^ 2 := sum_sq_transferVec_le hv x₁
  have hsq₃ : ∑ j, (x₁ j) ^ 2 ≤ ∑ j, (y₂₁ j) ^ 2 := minNormOptSol_sum_sq_le hfin₁ hy₂₁_opt
  have hsq₄ : ∑ j, (y₂₁ j) ^ 2 ≤ ∑ j, (x₂ j) ^ 2 := sum_sq_transferVec_le hv.symm x₂
  have hy₁₂_eq : y₁₂ = x₂ :=
    eq_minNormOptSol_of_sum_sq_le hfin₂ hy₁₂_opt (hsq₂.trans (hsq₃.trans hsq₄))
  have hy₁₁_opt : P₁.IsLPOptimal (transferVec P₁ P₁ L x₁) := by
    rw [StandardMILP.isLPOptimal_iff_dotProduct_eq_lpOptVal]
    refine ⟨isLPFeasible_transferVec
      (pairBipartiteColor_self_stable_of_le P₁ (by omega)) rfl rfl hx₁_feas, ?_⟩
    rw [dotProduct_transferVec rfl x₁]
    exact (StandardMILP.lpOptVal_eq_coe_of_isLPOptimal hx₁_opt).symm
  have hy₁₁_eq : transferVec P₁ P₁ L x₁ = x₁ :=
    eq_minNormOptSol_of_sum_sq_le hfin₁ hy₁₁_opt (sum_sq_transferVec_le rfl x₁)
  have h1 : transferVec P₁ P₁ L x₁ j₁ = x₁ j₁ := congrFun hy₁₁_eq j₁
  have h2 : y₁₂ j₂ = x₂ j₂ := congrFun hy₁₂_eq j₂
  change x₁ j₁ = x₂ j₂
  rw [← h1, ← h2]
  simp only [y₁₂, transferVec, hcol]

/-- Under stabilized variable-anchored bipartite 1-WL equivalence, two `(MILP, candidate variable)`
pairs share the same LP optimal value, minimum-`ℓ₂`-norm LP solution coordinate, branch LP values,
and strong branching score (with canonical `minNormOptSol`). -/
theorem sbScore_eq_of_anchoredWL_eq {m₁ n₁ m₂ n₂ L : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂} {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hL : m₁ + n₁ + m₂ + n₂ ≤ L)
    (hc : anchoredConsMultiset P₁ j₁ L = anchoredConsMultiset P₂ j₂ L)
    (hv : anchoredVarMultiset P₁ j₁ L = anchoredVarMultiset P₂ j₂ L)
    (hfin₁ : P₁.lpOptVal ≠ ⊤ ∧ P₁.lpOptVal ≠ ⊥) (f : ℝ → ℝ → ℝ) :
    P₁.lpOptVal = P₂.lpOptVal ∧
      minNormOptSol P₁ j₁ = minNormOptSol P₂ j₂ ∧
      (P₁.upBranchLP j₁ (minNormOptSol P₁ j₁)).lpOptVal =
        (P₂.upBranchLP j₂ (minNormOptSol P₂ j₂)).lpOptVal ∧
      (P₁.downBranchLP j₁ (minNormOptSol P₁ j₁)).lpOptVal =
        (P₂.downBranchLP j₂ (minNormOptSol P₂ j₂)).lpOptVal ∧
      (P₁.HasFiniteStrongBranchingGains (minNormOptSol P₁) j₁ ↔
        P₂.HasFiniteStrongBranchingGains (minNormOptSol P₂) j₂) ∧
      P₁.sbScore f (minNormOptSol P₁) j₁ = P₂.sbScore f (minNormOptSol P₂) j₂ := by
  have hc₀ : bipartiteConsMultiset P₁ L = bipartiteConsMultiset P₂ L := by
    rw [← anchoredConsMultiset_forget P₁ j₁ L, ← anchoredConsMultiset_forget P₂ j₂ L, hc]
  have hv₀ : bipartiteVarMultiset P₁ L = bipartiteVarMultiset P₂ L := by
    rw [← anchoredVarMultiset_forget P₁ j₁ L, ← anchoredVarMultiset_forget P₂ j₂ L, hv]
  have hval := lpOptVal_eq_of_bipartiteWL_eq hL hc₀ hv₀
  have hcol_anc := anchoredVarColor_anchor_eq_of_multiset_eq hv
  have hcol : bipartiteVarColor P₁ L j₁ = bipartiteVarColor P₂ L j₂ := by
    rw [← forgetAnchorColor_var P₁ j₁ L j₁, ← forgetAnchorColor_var P₂ j₂ L j₂, hcol_anc]
  have hx : minNormOptSol P₁ j₁ = minNormOptSol P₂ j₂ :=
    minNormOptSol_eq_of_bipartiteWL_eq hL hc₀ hv₀ hfin₁ hcol
  obtain ⟨hup_c, hup_v⟩ :=
    bipartiteMultiset_upBranchLP_eq_of_anchored_eq hc hv (minNormOptSol P₁ j₁)
  have hup_val : (P₁.upBranchLP j₁ (minNormOptSol P₁ j₁)).lpOptVal =
      (P₂.upBranchLP j₂ (minNormOptSol P₂ j₂)).lpOptVal := by
    rw [← hx]
    exact lpOptVal_eq_of_bipartiteWL_eq (by simpa using hL) hup_c hup_v
  obtain ⟨hdn_c, hdn_v⟩ :=
    bipartiteMultiset_downBranchLP_eq_of_anchored_eq hc hv (minNormOptSol P₁ j₁)
  have hdn_val : (P₁.downBranchLP j₁ (minNormOptSol P₁ j₁)).lpOptVal =
      (P₂.downBranchLP j₂ (minNormOptSol P₂ j₂)).lpOptVal := by
    rw [← hx]
    exact lpOptVal_eq_of_bipartiteWL_eq (by simpa using hL) hdn_c hdn_v
  refine ⟨hval, hx, hup_val, hdn_val, ?_, ?_⟩
  · simp only [StandardMILP.hasFiniteStrongBranchingGains_def, hval, hup_val, hdn_val]
  · simp only [StandardMILP.sbScore_def, StandardMILP.sbGainPlus_def,
      StandardMILP.sbGainMinus_def, hval, hup_val, hdn_val]

end Papers.arxiv_2512_09355
