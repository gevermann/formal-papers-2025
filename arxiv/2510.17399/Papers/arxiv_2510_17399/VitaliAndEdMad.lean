module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang He, Jintao Luo, Shuguo Zhang,
   "Ramsey regularity implies no MAD families without uniformization", arXiv:2510.17399v1,
   https://arxiv.org/abs/2510.17399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17399.Defs
public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Basic
public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Talagrand

import PaperLib.SetTheory.Descriptive.SuslinBaire
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Rat

/-!
# Vitali Sets, Hamel Bases, and Eventually-Different MAD Families in Good Pointclasses

Formalization of Theorems 3(1) and 3(3) of `arXiv:2510.17399v1` under standard Lean axioms, plus
the bridge to `PaperLib.SetTheory.CantorIdeal.Basic`:
- **Ideal-MAD bridge**: `finSetIdeal`, `edIdeal`, `edFinIdeal` as `Set.IsFreeIdeal`, and
  `IsIdealAlmostDisjoint`/`IsIdealMadFamily` ↔ `Set.IsIdealAD`/`Set.IsMaximalIdealAD`.
- **Theorem 3(1) (`mybibtex.tex:168`)**: `no_vitaliSet_of_ramsey`,
  `hamelBasis_vitaliSet_mem_pointclass`, `no_hamelBasis_of_ramsey`.
- **Theorem 3(3) (`mybibtex.tex:170, 178-179`)**: `no_dedekindInfinite_edMadFamily_of_ramsey`,
  `no_dedekindInfinite_edFinMadFamily_of_ramsey`, `no_analytic_edMadFamily`,
  `no_analytic_edFinMadFamily`.
-/

public section

namespace Set
export PaperLib.SetTheory.CantorIdeal
  (IsFreeIdeal IsIdealAD IsMaximalIdealAD frechetIdeal charSeqEquiv
    isFreeIdeal_frechetIdeal isIdealAD_iff charSeqEquiv_symm_apply)
end Set

namespace Papers.arxiv_2510_17399

/-! ### 1. Bridge to `PaperLib.SetTheory.CantorIdeal.Basic` -/

theorem finSetIdeal_carrier_eq_frechetIdeal :
    (finSetIdeal : Set (Set ℕ)) = Set.frechetIdeal ℕ := by ext A; simp

theorem isFreeIdeal_finSetIdeal : Set.IsFreeIdeal (finSetIdeal : Set (Set ℕ)) :=
  finSetIdeal_carrier_eq_frechetIdeal ▸ Set.isFreeIdeal_frechetIdeal

theorem isFreeIdeal_edIdeal : Set.IsFreeIdeal (edIdeal : Set (Set (ℕ × ℕ))) :=
  ⟨fun _ _ ↦ edIdeal.union_mem, fun _ _ ↦ edIdeal.subset_mem,
    fun _ ↦ finite_mem_edIdeal, edIdeal.univ_notMem⟩

theorem isFreeIdeal_edFinIdeal : Set.IsFreeIdeal (edFinIdeal : Set (Set UnderDiag)) :=
  ⟨fun _ _ ↦ edFinIdeal.union_mem, fun _ _ ↦ edFinIdeal.subset_mem,
    fun _ ↦ finite_mem_edFinIdeal, edFinIdeal.univ_notMem⟩

theorem boolToSet_eq_charSeqEquiv_symm (S : Type*) :
    (boolToSet : (S → Bool) → Set S) = (Set.charSeqEquiv S).symm := by
  funext x; ext s; simp [Set.charSeqEquiv_symm_apply]

theorem isIdealAlmostDisjoint_iff_isIdealAD {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)} :
    IsIdealAlmostDisjoint ℐ 𝒜 ↔ Set.IsIdealAD (ℐ : Set (Set S)) (boolToSet '' 𝒜) := by
  rw [isIdealAlmostDisjoint_iff, Set.isIdealAD_iff]
  refine ⟨fun ⟨hp, hd⟩ ↦ ⟨by rintro _ ⟨x, hx, rfl⟩; exact hp x hx, ?_⟩,
    fun ⟨hp, hd⟩ ↦ ⟨fun x hx ↦ hp ⟨x, hx, rfl⟩,
      fun x hx y hy hn ↦ hd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (boolToSet_injective.ne hn)⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hn
  exact hd x hx y hy (fun h ↦ hn (congrArg _ h))

theorem isIdealAlmostDisjoint_iff_isIdealAD_charSeqEquiv {S : Type*} {ℐ : SetIdeal S}
    {𝒜 : Set (S → Bool)} :
    IsIdealAlmostDisjoint ℐ 𝒜 ↔
      Set.IsIdealAD (ℐ : Set (Set S)) ((Set.charSeqEquiv S).symm '' 𝒜) :=
  boolToSet_eq_charSeqEquiv_symm S ▸ isIdealAlmostDisjoint_iff_isIdealAD

theorem isIdealMadFamily_iff_isMaximalIdealAD {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)} :
    IsIdealMadFamily ℐ 𝒜 ↔
      𝒜.Infinite ∧ Set.IsMaximalIdealAD (ℐ : Set (Set S)) (boolToSet '' 𝒜) := by
  rw [isIdealMadFamily_iff]
  refine ⟨fun ⟨hi, had, hm⟩ ↦ ⟨hi, ?_⟩,
    fun ⟨hi, hm⟩ ↦ ⟨hi, isIdealAlmostDisjoint_iff_isIdealAD.mpr hm.isIdealAD,
      fun C hC ↦ let ⟨_, ⟨x, hx, rfl⟩, h⟩ := hm.exists_inter_notMem hC
        ⟨x, hx, Set.inter_comm _ _ ▸ h⟩⟩⟩
  refine (isIdealAlmostDisjoint_iff_isIdealAD.mp had
    ).isMaximalIdealAD_iff_forall_exists_inter_notMem.mpr fun C hC ↦ ?_
  obtain ⟨x, hx, h⟩ := hm C hC
  exact ⟨_, ⟨x, hx, rfl⟩, Set.inter_comm _ _ ▸ h⟩

theorem IsIdealMadFamily.isMaximalIdealAD {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)}
    (h𝒜 : IsIdealMadFamily ℐ 𝒜) : Set.IsMaximalIdealAD (ℐ : Set (Set S)) (boolToSet '' 𝒜) :=
  (isIdealMadFamily_iff_isMaximalIdealAD.mp h𝒜).2

/-! ### 2. Theorem 3(1): No Vitali set or Hamel basis in `Γ` -/

private def isTriadic (q : ℚ) : Prop := ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (3 : ℚ) ^ k

private def isOddTriadic (q : ℚ) : Prop :=
  ∃ (a : ℤ) (k : ℕ), Odd a ∧ q = (a : ℚ) / (3 : ℚ) ^ k

private lemma isOddTriadic_div_iff {a : ℤ} {k : ℕ} :
    isOddTriadic ((a : ℚ) / (3 : ℚ) ^ k) ↔ Odd a := by
  refine ⟨fun ⟨a', k', ha', h⟩ ↦ ?_, fun ha ↦ ⟨a, k, ha, rfl⟩⟩
  have hnz : ∀ t : ℕ, (3 : ℚ) ^ t ≠ 0 := fun t ↦ pow_ne_zero t (by norm_num)
  have hz : a * (3 : ℤ) ^ k' = a' * (3 : ℤ) ^ k := by
    exact_mod_cast (by have := hnz k; have := hnz k'; field_simp at h; linarith :
      (a : ℚ) * 3 ^ k' = a' * 3 ^ k)
  have h3 : ∀ t : ℕ, Odd ((3 : ℤ) ^ t) := fun t ↦ (by decide : Odd (3 : ℤ)).pow
  simpa [Int.odd_mul, h3 k', h3 k, ha'] using congrArg Odd hz

private lemma not_isOddTriadic_sub_unit {q : ℚ} (hq : isTriadic q) (n : ℕ) :
    isOddTriadic (q - (1 : ℚ) / (3 : ℚ) ^ (n + 1)) ↔ ¬ isOddTriadic q := by
  obtain ⟨a, k, rfl⟩ := hq
  have hsub : (a : ℚ) / 3 ^ k - 1 / 3 ^ (n + 1) =
      ((a * 3 ^ (n + 1) - 3 ^ k : ℤ) : ℚ) / (3 : ℚ) ^ (k + (n + 1)) := by
    push_cast; rw [pow_add]; field_simp; ring
  have h3 : ∀ t : ℕ, Odd ((3 : ℤ) ^ t) := fun t ↦ (by decide : Odd (3 : ℤ)).pow
  rw [hsub, isOddTriadic_div_iff, isOddTriadic_div_iff]
  simp [Int.odd_sub, Int.odd_mul, h3, ← Int.not_odd_iff_even]

private def triadicSetoid : Setoid ℚ where
  r x y := isTriadic (x - y)
  iseqv := ⟨fun _ ↦ ⟨0, 0, by simp⟩,
    fun ⟨a, k, h⟩ ↦ ⟨-a, k, by rw [← neg_sub, h]; push_cast; ring⟩,
    fun ⟨a₁, k₁, h₁⟩ ⟨a₂, k₂, h₂⟩ ↦ ⟨a₁ * 3 ^ k₂ + a₂ * 3 ^ k₁, k₁ + k₂, by
      rw [← sub_add_sub_cancel _ _ _, h₁, h₂]; push_cast; rw [pow_add]; field_simp⟩⟩

private noncomputable def parityFlipSet : Set ℚ :=
  {q : ℚ | isOddTriadic (q - Quotient.out (Quotient.mk triadicSetoid q))}

private lemma mem_parityFlipSet_sub_unit_iff (q : ℚ) (n : ℕ) :
    q - (1 : ℚ) / (3 : ℚ) ^ (n + 1) ∈ parityFlipSet ↔ q ∉ parityFlipSet := by
  let q' := q - (1 : ℚ) / (3 : ℚ) ^ (n + 1)
  let r := Quotient.out (Quotient.mk triadicSetoid q)
  have hrel : triadicSetoid q' q := ⟨-1, n + 1, by simp [q']; ring⟩
  have hr : isTriadic (q - r) := Quotient.exact (Quotient.out_eq (Quotient.mk triadicSetoid q)).symm
  change isOddTriadic (q' - Quotient.out (Quotient.mk triadicSetoid q')) ↔ ¬ isOddTriadic (q - r)
  rw [congrArg Quotient.out (Quotient.sound hrel),
    show q' - r = (q - r) - (1 : ℚ) / (3 : ℚ) ^ (n + 1) by simp [q']; ring]
  exact not_isOddTriadic_sub_unit hr n

private noncomputable def ternarySum (x : Descriptive.InfSubNat) : ℝ :=
  ∑' n : ℕ, if x.toCantor n then (1 : ℝ) / (3 : ℝ) ^ (n + 1) else 0

private lemma summable_ternaryBound : Summable (fun n : ℕ ↦ (1 : ℝ) / (3 : ℝ) ^ (n + 1)) := by
  simpa [pow_succ, one_div, mul_comm] using
    (summable_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 3 : ℝ)

private lemma continuous_ternarySum : Continuous ternarySum :=
  continuous_tsum (u := fun n : ℕ ↦ (1 : ℝ) / (3 : ℝ) ^ (n + 1))
    (fun n ↦ (continuous_of_discreteTopology (f := fun b : Bool ↦
      if b then (1 : ℝ) / (3 : ℝ) ^ (n + 1) else 0)).comp
      (Descriptive.InfSubNat.continuous_toCantor_apply n))
    summable_ternaryBound fun n x ↦ by cases x.toCantor n <;> simp

private lemma ternarySum_shiftMap (x : Descriptive.InfSubNat) :
    ternarySum (Descriptive.shiftMap x) = ternarySum x - (1 : ℝ) / (3 : ℝ) ^ (x.min + 1) := by
  let f (y : Descriptive.InfSubNat) (n : ℕ) : ℝ :=
    if y.toCantor n then (1 : ℝ) / (3 : ℝ) ^ (n + 1) else 0
  have hsum (y) : Summable (f y) := summable_ternaryBound.of_nonneg_of_le
    (fun n ↦ by dsimp [f]; split_ifs <;> positivity)
    (fun n ↦ by dsimp [f]; split_ifs <;> [exact le_rfl; positivity])
  have hsub : ternarySum x - ternarySum (Descriptive.shiftMap x) =
      ∑' n : ℕ, if n = x.min then (1 : ℝ) / (3 : ℝ) ^ (x.min + 1) else 0 := by
    rw [ternarySum, ternarySum, ← (hsum x).tsum_sub (hsum _)]
    refine congrArg tsum (funext fun n ↦ ?_)
    by_cases hn : n = x.min
    · subst hn
      simp [f, (Descriptive.InfSubNat.toCantor_eq_true_iff x x.min).mpr x.min_mem,
        (Descriptive.InfSubNat.toCantor_eq_false_iff (Descriptive.shiftMap x) x.min).mpr (by simp)]
    · simp only [one_div, f, hn, ↓reduceIte]
      have hsc : (Descriptive.shiftMap x).toCantor n = x.toCantor n :=
        Bool.eq_iff_iff.mpr (by simp [hn])
      rw [hsc, sub_self]
  rw [tsum_ite_eq] at hsub; linarith

/-- **Theorem 3(1) (`mybibtex.tex:168`, Vitali sets)**: if `Γ` is a good pointclass and every set
in `Γ` has the Ramsey property, then there is no Vitali set (`Descriptive.IsVitaliSet`) in `Γ`. -/
theorem no_vitaliSet_of_ramsey {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    (hR : PointclassHasRamseyProperty Γ) (V : Set ℝ) (hV : Descriptive.IsVitaliSet V) :
    ¬ Γ V := by
  intro hΓV; have _ : PolishSpace ℕ := inferInstance
  obtain ⟨enumQ, henumQ⟩ := exists_surjective_nat ℚ
  let S : Set ℕ := {n : ℕ | enumQ n ∈ parityFlipSet}
  let addRat : ℝ × ℕ → ℝ := fun p ↦ p.1 + (enumQ p.2 : ℝ)
  have hW : Γ (addRat '' (V ×ˢ S)) := hΓ.image_mem
    (continuous_fst.add ((continuous_of_discreteTopology (f := fun n ↦ (enumQ n : ℝ))).comp
      continuous_snd))
    (hΓ.prod_mem hΓV (hΓ.clopen_mem (isClopen_discrete S)))
  have hW_iff (x : ℝ) : x ∈ addRat '' (V ×ˢ S) ↔
      ∃ v ∈ V, ∃ q ∈ parityFlipSet, v + (q : ℝ) = x := by
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, S, Set.mem_ofPred_eq, addRat]
    exact ⟨fun ⟨v, n, ⟨hv, hn⟩, hEq⟩ ↦ ⟨v, hv, enumQ n, hn, hEq⟩,
      fun ⟨v, hv, q, hq, hEq⟩ ↦ let ⟨n, hn⟩ := henumQ q; ⟨v, n, ⟨hv, hn ▸ hq⟩, hn ▸ hEq⟩⟩
  obtain ⟨w, hw⟩ := hasRamseyProperty_iff.mp ((pointclassHasRamseyProperty_iff.mp hR)
    (ternarySum ⁻¹' (addRat '' (V ×ˢ S))) (hΓ.preimage_mem continuous_ternarySum hW))
  let q₀ : ℚ := (1 : ℚ) / (3 : ℚ) ^ (w.min + 1)
  have hflip : ternarySum w ∈ addRat '' (V ×ˢ S) ↔
      ternarySum (Descriptive.shiftMap w) ∉ addRat '' (V ×ˢ S) := by
    obtain ⟨v, hv, q, hq⟩ := hV.exists_rep (ternarySum w)
    have htw : ternarySum w = v + (q : ℝ) := by linarith
    have hmem (r : ℚ) : v + (r : ℝ) ∈ addRat '' (V ×ˢ S) ↔ r ∈ parityFlipSet := by
      rw [hW_iff]
      refine ⟨fun ⟨v', hv', q', hq', hEq⟩ ↦ ?_, fun hr ↦ ⟨v, hv, r, hr, rfl⟩⟩
      have hv_eq := hV.isPartialVitaliSet.eq_of_sub_eq_rat hv' hv
        (q := r - q') (by push_cast; linarith)
      subst hv_eq; exact (Rat.cast_injective (add_left_cancel hEq)) ▸ hq'
    have h1 : ternarySum w ∈ addRat '' (V ×ˢ S) ↔ q ∈ parityFlipSet := htw.symm ▸ hmem q
    have h2 : ternarySum (Descriptive.shiftMap w) ∈ addRat '' (V ×ˢ S) ↔
        q - q₀ ∈ parityFlipSet := by
      rw [ternarySum_shiftMap, show (1 : ℝ) / (3 : ℝ) ^ (w.min + 1) = (q₀ : ℝ) by simp [q₀], htw,
        show v + (q : ℝ) - (q₀ : ℝ) = v + ((q - q₀ : ℚ) : ℝ) by push_cast; ring]
      exact hmem (q - q₀)
    rw [h1, h2]; have := mem_parityFlipSet_sub_unit_iff q w.min; tauto
  rcases hw with hsub | hdisj
  · exact (hflip.mp (hsub (Descriptive.self_mem_infSubCube w)))
      (hsub (Descriptive.shiftMap_subset w))
  · exact (Set.disjoint_left.mp hdisj (Descriptive.self_mem_infSubCube w))
      (hflip.mpr (Set.disjoint_left.mp hdisj (Descriptive.shiftMap_subset w)))

/-- If a Hamel basis `B` of `ℝ` over `ℚ` belongs to a good pointclass `Γ`, then `Γ` contains a
Vitali set (`Descriptive.IsVitaliSet`). -/
theorem hamelBasis_vitaliSet_mem_pointclass {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {B : Set ℝ} (hB : IsHamelBasis B) (hΓB : Γ B) :
    ∃ V : Set ℝ, Descriptive.IsVitaliSet V ∧ Γ V := by
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  have hBdiff : Γ (B \ {b₀}) := hΓ.inter_mem hΓB (hΓ.isOpen_mem isOpen_compl_singleton)
  obtain ⟨enumQ, henumQ⟩ := exists_surjective_nat ℚ
  let spanLe (k : ℕ) : Set ℝ :=
    (fun p : (Fin k → ℕ) × (Fin k → ℝ) ↦ ∑ i : Fin k, (enumQ (p.1 i) : ℝ) * p.2 i) ''
      ((Set.univ : Set (Fin k → ℕ)) ×ˢ {f : Fin k → ℝ | ∀ i : Fin k, f i ∈ B \ {b₀}})
  have hspanLe (k : ℕ) : Γ (spanLe k) := by
    have _ : PolishSpace (Fin k → ℕ) := TauCeti.polishSpace_pi_of_discreteTopology
    let P (n : ℕ) : Set (Fin k → ℝ) :=
      if h : n < k then (fun f : Fin k → ℝ ↦ f ⟨n, h⟩) ⁻¹' (B \ {b₀}) else Set.univ
    have hEq : {f : Fin k → ℝ | ∀ i : Fin k, f i ∈ B \ {b₀}} = ⋂ n : ℕ, P n := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_iInter, P]
      exact ⟨fun hf n ↦ if h : n < k then by simpa [h] using hf ⟨n, h⟩ else by simp [h],
        fun hf i ↦ by simpa [i.isLt] using hf i.1⟩
    have hcoord : Γ {f : Fin k → ℝ | ∀ i : Fin k, f i ∈ B \ {b₀}} :=
      hEq ▸ hΓ.iInter_mem fun n ↦ if h : n < k then by
        simpa [P, h] using hΓ.preimage_mem (X := Fin k → ℝ) (Y := ℝ)
          (continuous_apply (⟨n, h⟩ : Fin k)) hBdiff
        else by simpa [P, h] using hΓ.univ_mem
    exact hΓ.image_mem (continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_of_discreteTopology (f := fun n ↦ (enumQ n : ℝ))).comp
        ((continuous_apply i).comp continuous_fst)).mul ((continuous_apply i).comp continuous_snd))
      (hΓ.prod_mem hΓ.univ_mem hcoord)
  have hspan_eq : (Submodule.span ℚ (B \ {b₀}) : Set ℝ) = ⋃ k : ℕ, spanLe k := by
    ext x; simp only [SetLike.mem_coe, Set.mem_iUnion, spanLe, Set.mem_image, Set.mem_prod,
      Set.mem_univ, true_and, Prod.exists]
    refine ⟨fun hx ↦ ?_, fun ⟨k, qf, f, hf, hEq⟩ ↦ hEq ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (enumQ (qf i)) (Submodule.subset_span (hf i))⟩
    obtain ⟨c, hc_sub, hc_sum⟩ := Submodule.mem_span_set.mp hx
    let iso := c.support.equivFin
    choose idx hidx using fun i : Fin c.support.card ↦ henumQ (c (iso.symm i).1)
    refine ⟨c.support.card, idx, fun i ↦ (iso.symm i).1, fun i ↦ hc_sub (iso.symm i).2, ?_⟩
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hidx i],
      Fintype.sum_equiv iso.symm _ (fun a ↦ (c a.1 : ℝ) * a.1) fun _ ↦ rfl,
      Finset.univ_eq_attach, Finset.sum_attach c.support (fun a ↦ (c a : ℝ) * a)]
    simpa only [Finsupp.sum, Rat.smul_def] using hc_sum
  exact ⟨(fun h : ℝ ↦ b₀⁻¹ * h) '' (Submodule.span ℚ (B \ {b₀}) : Set ℝ),
    hB.isVitaliSet_smul_span_diff hb₀,
    hΓ.image_mem (continuous_const.mul continuous_id) (hspan_eq ▸ hΓ.iUnion_mem hspanLe)⟩

/-- **Theorem 3(1) (`mybibtex.tex:168`, Hamel bases)**: if `Γ` is a good pointclass and every set
in `Γ` has the Ramsey property, then there is no Hamel basis (`IsHamelBasis`) in `Γ`. -/
theorem no_hamelBasis_of_ramsey {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    (hR : PointclassHasRamseyProperty Γ) (B : Set ℝ) (hB : IsHamelBasis B) : ¬ Γ B := fun hΓB ↦
  let ⟨V, hV, hΓV⟩ := hamelBasis_vitaliSet_mem_pointclass hΓ hB hΓB
  no_vitaliSet_of_ramsey hΓ hR V hV hΓV

/-! ### 3. Theorem 3(3): No Dedekind-infinite `𝓔𝓓`-MAD or `𝓔𝓓_fin`-MAD family in `Γ` -/

private def blockStart (k : ℕ) : ℕ := k * (k + 5) / 2

private lemma blockStart_succ (k : ℕ) : blockStart (k + 1) = blockStart k + k + 3 := by
  have h : (k + 1) * (k + 1 + 5) = k * (k + 5) + 2 * (k + 3) := by ring
  simp only [blockStart, h]; omega

private lemma blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [blockStart_succ]; omega

private lemma exists_lt_blockStart_succ (n : ℕ) : ∃ j, n < blockStart (j + 1) :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (blockStart_strictMono.id_le (n + 1))⟩

private def blockOf (n : ℕ) : ℕ := Nat.find (exists_lt_blockStart_succ n)

private lemma blockStart_le_blockOf (n : ℕ) : blockStart (blockOf n) ≤ n := by
  cases h : blockOf n with
  | zero => simp [blockStart]
  | succ j =>
    exact Nat.le_of_not_lt (Nat.find_min (exists_lt_blockStart_succ n)
      (by change j < blockOf n; omega))

private lemma blockOf_add_eq {j r : ℕ} (hr : r < j + 3) : blockOf (blockStart j + r) = j := by
  have hlt : blockStart j + r < blockStart (j + 1) := by rw [blockStart_succ]; omega
  rcases lt_trichotomy (blockOf (blockStart j + r)) j with h1 | h1 | h1
  · exact absurd (lt_of_lt_of_le (Nat.find_spec (exists_lt_blockStart_succ _))
      (blockStart_strictMono.monotone h1)) (by omega)
  · exact h1
  · exact absurd (lt_of_lt_of_le hlt (blockStart_strictMono.monotone h1))
      (Nat.not_lt.mpr (blockStart_le_blockOf _))

private lemma exists_infSubCube_of_blockChoices (w : Descriptive.InfSubNat)
    (mIdx nIdx : ℕ → ℕ) (vIdx : ∀ j : ℕ, Fin (j + 1) → ℕ)
    (hmv : ∀ j : ℕ, mIdx j < vIdx j 0) (hv : ∀ j : ℕ, StrictMono (vIdx j))
    (hvn : ∀ j : ℕ, vIdx j (Fin.last j) < nIdx j) (hnm : ∀ j : ℕ, nIdx j < mIdx (j + 1)) :
    ∃ y ∈ Descriptive.infSubCube w, ∀ j : ℕ,
      y.enum (blockStart j) = w.enum (mIdx j) ∧
      y.enum (blockStart j + j + 2) = w.enum (nIdx j) ∧
      ∀ t : Fin (j + 1), y.enum (blockStart j + 1 + t.1) = w.enum (vIdx j t) := by
  let raw (n : ℕ) : ℕ :=
    let j := blockOf n; let r := n - blockStart j
    if r = 0 then mIdx j else if hr : r - 1 < j + 1 then vIdx j ⟨r - 1, hr⟩ else nIdx j
  have hraw_eq (j r : ℕ) (hr : r < j + 3) : raw (blockStart j + r) =
      if r = 0 then mIdx j else if hr : r - 1 < j + 1 then vIdx j ⟨r - 1, hr⟩ else nIdx j := by
    dsimp only [raw]; rw [blockOf_add_eq hr, Nat.add_sub_cancel_left]
  have hraw_m (j : ℕ) : raw (blockStart j) = mIdx j := by simpa using hraw_eq j 0 (by omega)
  have hraw_v (j r : ℕ) (hr : r < j + 1) : raw (blockStart j + 1 + r) = vIdx j ⟨r, hr⟩ := by
    rw [Nat.add_assoc, hraw_eq j (1 + r) (by omega)]
    split_ifs <;> first | omega | exact congrArg (vIdx j) (Fin.ext (by dsimp; omega))
  have hraw_n (j : ℕ) : raw (blockStart j + j + 2) = nIdx j := by
    rw [Nat.add_assoc, hraw_eq j (j + 2) (by omega)]; split_ifs <;> first | contradiction | omega
  have hraw_lt (n : ℕ) : raw n < raw (n + 1) := by
    let j := blockOf n; let r := n - blockStart j
    have hle : blockStart j ≤ n := blockStart_le_blockOf n
    have hlt : n < blockStart (j + 1) := Nat.find_spec (exists_lt_blockStart_succ n)
    have hs := blockStart_succ j
    by_cases hr2 : r = j + 2
    · rw [congrArg raw (by omega : n = blockStart j + j + 2),
        congrArg raw (by omega : n + 1 = blockStart (j + 1)), hraw_n, hraw_m]; exact hnm j
    · rcases Nat.eq_zero_or_pos r with hr0 | _
      · rw [congrArg raw (by omega : n = blockStart j),
          congrArg raw (by omega : n + 1 = blockStart j + 1 + 0),
          hraw_m, hraw_v j 0 (by omega)]; exact hmv j
      · by_cases hrmid : r < j + 1
        · rw [congrArg raw (by omega : n = blockStart j + 1 + (r - 1)),
            congrArg raw (by omega : n + 1 = blockStart j + 1 + r),
            hraw_v j (r - 1) (by omega), hraw_v j r hrmid]
          exact hv j (Fin.lt_def.mpr (by dsimp; omega))
        · rw [congrArg raw (by omega : n = blockStart j + 1 + j),
            congrArg raw (by omega : n + 1 = blockStart j + j + 2),
            hraw_v j j (by omega), hraw_n]; exact hvn j
  refine ⟨Descriptive.InfSubNat.ofStrictMono (fun n ↦ w.enum (raw n))
    (w.strictMono_enum.comp (strictMono_nat_of_lt_succ hraw_lt)),
    Descriptive.mem_infSubCube_iff.mpr (by rintro _ ⟨k, rfl⟩; exact w.enum_mem (raw k)),
    fun j ↦ by rw [Descriptive.InfSubNat.enum_ofStrictMono]
               exact ⟨congrArg w.enum (hraw_m j), congrArg w.enum (hraw_n j),
                 fun t ↦ congrArg w.enum (hraw_v j t.1 t.2)⟩⟩

private lemma right_le_natPair (a b : ℕ) : b ≤ Nat.pair a b := by
  rw [Nat.pair]; split_ifs with h
  · have := Nat.le_mul_self b; omega
  · have := Nat.le_of_not_lt h; have := Nat.le_mul_self a; omega

private lemma exists_strictMono_mem_of_le_ncard {J : Set ℕ} (hJfin : J.Finite) {N : ℕ}
    (hlt : N ≤ J.ncard) : ∃ f : Fin N → ℕ, StrictMono f ∧ ∀ r, f r ∈ J := by
  have hlt' : N ≤ hJfin.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card _ hJfin]
  let iso := hJfin.toFinset.orderIsoOfFin rfl
  exact ⟨fun r ↦ (iso ⟨r.1, r.isLt.trans_le hlt'⟩).1,
    fun _ _ h ↦ iso.strictMono (Fin.lt_def.mpr (Fin.lt_def.mp h)),
    fun r ↦ hJfin.mem_toFinset.mp (iso ⟨r.1, r.isLt.trans_le hlt'⟩).2⟩

private theorem no_dedekindInfinite_idealMad_of_ramsey_aux {S : Type} [Countable S]
    {ℐ : SetIdeal S} {col row : S → ℕ}
    (hFin : ∀ F : Set S, F.Finite → F ∈ ℐ)
    (hPos : ∀ {E : Set S}, E ∉ ℐ → ∀ M N : ℕ,
      ∃ i ≥ M, ∃ e : Fin N → S, StrictMono (row ∘ e) ∧ ∀ r, e r ∈ E ∧ col (e r) = i)
    (hBound : ∀ {B : Set S}, B ∈ ℐ →
      ∃ M K : ℕ, ∀ i ≥ M, {s ∈ B | col s = i}.Finite ∧ {s ∈ B | col s = i}.ncard ≤ K)
    {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ) (hR : PointclassHasRamseyProperty Γ)
    {𝒜 : Set (S → Bool)} (hInf : IsDedekindInfinite 𝒜)
    (hMad : IsIdealMadFamily ℐ 𝒜) (hΓ𝒜 : Γ 𝒜) : False := by
  have _ : PolishSpace (S → Bool) := TauCeti.polishSpace_pi_of_discreteTopology
  have _ : Nonempty S := by
    by_contra hEmp; have _ : IsEmpty S := not_nonempty_iff.mp hEmp
    exact ℐ.univ_notMem (hFin Set.univ Set.finite_univ)
  obtain ⟨seq, hseq_inj⟩ := isDedekindInfinite_iff.mp hInf
  let A' (m : ℕ) : Set S := boolToSet (seq m).1 \ ⋃ i ∈ Finset.range m, boolToSet (seq i).1
  have hA'_disj : Pairwise fun m₁ m₂ ↦ Disjoint (A' m₁) (A' m₂) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne.lt_or_gt.elim
      (fun h ↦ hs₂.2 (Set.mem_biUnion (Finset.mem_range.mpr h) hs₁.1))
      (fun h ↦ hs₁.2 (Set.mem_biUnion (Finset.mem_range.mpr h) hs₂.1))
  have hA'_notMem (m : ℕ) : A' m ∉ ℐ := fun hm ↦
    hMad.isIdealAlmostDisjoint.notMem_ideal (seq m).2 (ℐ.subset_mem (fun s hs ↦ by
      by_cases h : ∃ i ∈ Finset.range m, s ∈ boolToSet (seq i).1
      · obtain ⟨i, hi, hsi⟩ := h; exact Or.inr (Set.mem_biUnion hi ⟨hs, hsi⟩)
      · exact Or.inl ⟨hs, fun hu ↦ let ⟨i, hi, hsi⟩ := Set.mem_iUnion₂.mp hu; h ⟨i, hi, hsi⟩⟩)
      (ℐ.union_mem hm (ℐ.biUnion_finset_mem (Finset.range m) _ fun i hi ↦
        hMad.isIdealAlmostDisjoint.inter_mem_ideal (seq m).2 (seq i).2
          (fun hEq ↦ (Finset.mem_range.mp hi).ne (hseq_inj (Subtype.ext hEq)).symm))))
  have hInter_seq {E : Set S} (m₀ : ℕ) (hE : E ⊆ ⋃ m : ℕ, A' m) (hEm₀ : E ∩ A' m₀ ∈ ℐ) :
      E ∩ boolToSet (seq m₀).1 ∈ ℐ :=
    ℐ.subset_mem (by
      rintro s ⟨hsE, hsm₀⟩; obtain ⟨m, hsm⟩ := Set.mem_iUnion.mp (hE hsE)
      rcases lt_trichotomy m m₀ with hlt | rfl | hgt
      · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hlt) ⟨hsm₀, hsm.1⟩)
      · exact Or.inl ⟨hsE, hsm⟩
      · exact False.elim (hsm.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) hsm₀)))
      (ℐ.union_mem hEm₀ (ℐ.biUnion_finset_mem (Finset.range m₀) _ fun m hm ↦
        hMad.isIdealAlmostDisjoint.inter_mem_ideal (seq m₀).2 (seq m).2
          (fun hEq ↦ (Finset.mem_range.mp hm).ne (hseq_inj (Subtype.ext hEq)).symm)))
  let colSeq : ℕ → ℕ :=
    Nat.rec (hPos (hA'_notMem (Nat.unpair 0).1) 0 (Nat.unpair 0).2).choose
      fun k ck ↦ (hPos (hA'_notMem (Nat.unpair (k + 1)).1) (ck + 1) (Nat.unpair (k + 1)).2).choose
  have hcolSeq_mono : StrictMono colSeq := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hPos (hA'_notMem (Nat.unpair (k + 1)).1)
      (colSeq k + 1) (Nat.unpair (k + 1)).2).choose_spec.1
  let c (m N : ℕ) : ℕ := colSeq (Nat.pair m N)
  have hc_inj {m₁ N₁ m₂ N₂ : ℕ} (hEq : c m₁ N₁ = c m₂ N₂) : m₁ = m₂ ∧ N₁ = N₂ := by
    simpa [Nat.unpair_pair] using Prod.ext_iff.mp (congrArg Nat.unpair (hcolSeq_mono.injective hEq))
  have hle_c (m N : ℕ) : N ≤ c m N := (right_le_natPair m N).trans (hcolSeq_mono.id_le _)
  have hcol_spec : ∀ k : ℕ, ∃ e : Fin (Nat.unpair k).2 → S, StrictMono (row ∘ e) ∧
      ∀ r, e r ∈ A' (Nat.unpair k).1 ∧ col (e r) = colSeq k
    | 0 => (hPos (hA'_notMem (Nat.unpair 0).1) 0 (Nat.unpair 0).2).choose_spec.2
    | k + 1 => (hPos (hA'_notMem (Nat.unpair (k + 1)).1)
        (colSeq k + 1) (Nat.unpair (k + 1)).2).choose_spec.2
  have hpt_ex (m N : ℕ) : ∃ e : Fin N → S,
      StrictMono (row ∘ e) ∧ ∀ r, e r ∈ A' m ∧ col (e r) = c m N := by
    have hk := Nat.unpair_pair m N; obtain ⟨e, he_mono, he_mem⟩ := hcol_spec (Nat.pair m N)
    refine ⟨e ∘ Fin.cast (congrArg Prod.snd hk).symm, he_mono.comp (fun _ _ h ↦ h), fun r ↦ ?_⟩
    have h1 := he_mem (Fin.cast (congrArg Prod.snd hk).symm r)
    exact ⟨by simpa [congrArg Prod.fst hk] using h1.1, h1.2⟩
  let pt (m N : ℕ) : Fin N → S := (hpt_ex m N).choose
  have hpt_mono (m N) : StrictMono (row ∘ pt m N) := (hpt_ex m N).choose_spec.1
  have hpt_mem (m N) (r : Fin N) : pt m N r ∈ A' m := ((hpt_ex m N).choose_spec.2 r).1
  have hpt_col (m N) (r : Fin N) : col (pt m N r) = c m N := ((hpt_ex m N).choose_spec.2 r).2
  have hpt_congr : ∀ {m₁ N₁ m₂ N₂} {r₁ : Fin N₁} {r₂ : Fin N₂},
      m₁ = m₂ → N₁ = N₂ → r₁.1 = r₂.1 → pt m₁ N₁ r₁ = pt m₂ N₂ r₂ := by
    rintro _ _ _ _ _ _ rfl rfl hv; exact congrArg _ (Fin.ext hv)
  have hpt_eq_iff {m₁ N₁ m₂ N₂} {r₁ : Fin N₁} {r₂ : Fin N₂}
      (hEq : pt m₁ N₁ r₁ = pt m₂ N₂ r₂) : m₁ = m₂ ∧ N₁ = N₂ ∧ r₁.1 = r₂.1 := by
    have hm : m₁ = m₂ := by_contra fun hne ↦
      Set.disjoint_left.mp (hA'_disj hne) (hpt_mem m₁ N₁ r₁) (hEq ▸ hpt_mem m₂ N₂ r₂)
    subst hm
    have hN : N₁ = N₂ := (hc_inj (by rw [← hpt_col m₁ N₁ r₁, ← hpt_col m₁ N₂ r₂, hEq])).2
    subst hN; exact ⟨rfl, rfl, congrArg Fin.val ((hpt_mono m₁ N₁).injective (congrArg row hEq))⟩
  let edBlockSet (z : Descriptive.InfSubNat) : Set S :=
    {s : S | ∃ (k : ℕ) (r : Fin (k + 1)) (hv : z.enum (blockStart k + 1 + r.1) <
        z.enum (blockStart k + k + 2)),
      s = pt (z.enum (blockStart k)) (z.enum (blockStart k + k + 2))
        ⟨z.enum (blockStart k + 1 + r.1), hv⟩}
  let edBlockMap (z : Descriptive.InfSubNat) : S → Bool := setToBool (edBlockSet z)
  have hcont_block : Continuous edBlockMap := by
    rw [continuous_pi_iff]; intro s
    have hclopen : IsClopen {z : Descriptive.InfSubNat | s ∈ edBlockSet z} := by
      by_cases hex : ∃ (m N v : ℕ) (hv : v < N), s = pt m N ⟨v, hv⟩
      · obtain ⟨m₀, N₀, v₀, hv₀, rfl⟩ := hex
        have hEq : {z : Descriptive.InfSubNat | pt m₀ N₀ ⟨v₀, hv₀⟩ ∈ edBlockSet z} =
            ⋃ k ∈ Finset.range (m₀ + 1), ⋃ r ∈ (Finset.univ : Finset (Fin (k + 1))),
              ({z | z.enum (blockStart k) = m₀} ∩ {z | z.enum (blockStart k + k + 2) = N₀} ∩
               {z | z.enum (blockStart k + 1 + r.1) = v₀}) := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
            Finset.mem_range, Finset.mem_univ, edBlockSet]
          refine ⟨fun ⟨k, r, _, hpt⟩ ↦ ?_, fun ⟨k, _, r, _, ⟨hm, hN⟩, hv⟩ ↦ ?_⟩
          · obtain ⟨hm, hN, hv⟩ := hpt_eq_iff hpt
            exact ⟨k, Nat.lt_succ_of_le ((blockStart_strictMono.id_le k).trans
              (hm ▸ z.le_enum (blockStart k))), r, trivial, ⟨hm.symm, hN.symm⟩, hv.symm⟩
          · exact ⟨k, r, z.enum_lt_enum.mpr (by omega), hpt_congr hm.symm hN.symm hv.symm⟩
        exact hEq ▸ (Finset.range (m₀ + 1)).finite_toSet.isClopen_biUnion fun k _ ↦
          Finset.univ.finite_toSet.isClopen_biUnion fun r _ ↦
            (((isClopen_discrete {m₀}).preimage (Descriptive.InfSubNat.continuous_enum _)).inter
              ((isClopen_discrete {N₀}).preimage (Descriptive.InfSubNat.continuous_enum _))).inter
              ((isClopen_discrete {v₀}).preimage (Descriptive.InfSubNat.continuous_enum _))
      · exact (by ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            edBlockSet]; rintro ⟨k, r, hv, hpt⟩; exact hex ⟨_, _, _, hv, hpt⟩ :
          {z : Descriptive.InfSubNat | s ∈ edBlockSet z} = ∅) ▸ isClopen_empty
    rw [continuous_discrete_rng]; rintro (_ | _)
    · exact (by ext z; simp [edBlockMap] : (fun z ↦ edBlockMap z s) ⁻¹' {false} =
        {z : Descriptive.InfSubNat | s ∈ edBlockSet z}ᶜ) ▸ hclopen.isClosed.isOpen_compl
    · exact (by ext z; simp [edBlockMap] : (fun z ↦ edBlockMap z s) ⁻¹' {true} =
        {z : Descriptive.InfSubNat | s ∈ edBlockSet z}) ▸ hclopen.isOpen
  have hBlock_sub_A' (z : Descriptive.InfSubNat) : edBlockSet z ⊆ ⋃ m : ℕ, A' m := by
    rintro _ ⟨k, r, hv, rfl⟩; exact Set.mem_iUnion.mpr ⟨z.enum (blockStart k), hpt_mem _ _ _⟩
  have hnotMem_of_blocks (y : Descriptive.InfSubNat) (T : Set S)
      (hT : ∀ K : ℕ, ∃ j ≥ K, ∀ t : Fin (j + 1), ∃ hv : y.enum (blockStart j + 1 + t.1) <
        y.enum (blockStart j + j + 2), pt (y.enum (blockStart j))
          (y.enum (blockStart j + j + 2)) ⟨y.enum (blockStart j + 1 + t.1), hv⟩ ∈ T) :
      T ∉ ℐ := fun hT_mem ↦ by
    obtain ⟨M, K, hMK⟩ := hBound hT_mem; obtain ⟨j, hj, hTj⟩ := hT (max M K)
    obtain ⟨hfin, hcard⟩ := hMK _ ((le_max_left M K).trans <| hj.trans <|
      (blockStart_strictMono.id_le j).trans <|
        (Nat.le_trans (by omega) (y.le_enum (blockStart j + j + 2))).trans (hle_c _ _))
    let f (t : Fin (j + 1)) : S := pt (y.enum (blockStart j)) (y.enum (blockStart j + j + 2))
      ⟨y.enum (blockStart j + 1 + t.1), y.enum_lt_enum.mpr (by omega)⟩
    have hf_inj : Function.Injective f := fun t₁ t₂ hEq ↦
      Fin.ext (by have := y.enum_injective (hpt_eq_iff hEq).2.2; omega)
    have hle : j + 1 ≤ {s ∈ T | col s = c (y.enum (blockStart j))
        (y.enum (blockStart j + j + 2))}.ncard := by
      rw [← Nat.card_fin (j + 1), ← Set.ncard_range_of_injective hf_inj]
      exact Set.ncard_le_ncard
        (by rintro _ ⟨t, rfl⟩; obtain ⟨_, ht⟩ := hTj t; exact ⟨ht, hpt_col _ _ _⟩) hfin
    have := hle.trans hcard; have := le_max_right M K; omega
  have hBlock_notMem (z : Descriptive.InfSubNat) : edBlockSet z ∉ ℐ :=
    hnotMem_of_blocks z (edBlockSet z) fun K ↦
      ⟨K, le_rfl, fun t ↦ ⟨z.enum_lt_enum.mpr (by omega), K, t, _, rfl⟩⟩
  have hClaim1 (w : Descriptive.InfSubNat) (E : Set S) (hEw : E ⊆ edBlockSet w) (hE : E ∉ ℐ) :
      ∃ y ∈ Descriptive.infSubCube w, edBlockSet y ⊆ E := by
    have hstep (k₀ j : ℕ) : ∃ k ≥ k₀, ∃ r : Fin (j + 1) → Fin (k + 1), StrictMono r ∧
        ∀ t : Fin (j + 1), pt (w.enum (blockStart k)) (w.enum (blockStart k + k + 2))
          ⟨w.enum (blockStart k + 1 + (r t).1), w.enum_lt_enum.mpr (by omega)⟩ ∈ E := by
      let F := ⋃ k ∈ Finset.range k₀,
        {s ∈ edBlockSet w | col s = c (w.enum (blockStart k)) (w.enum (blockStart k + k + 2))}
      have hF_fin : F.Finite := (Finset.range k₀).finite_toSet.biUnion fun k _ ↦
        (Set.finite_range (pt (w.enum (blockStart k)) (w.enum (blockStart k + k + 2)))).subset
          (by rintro _ ⟨⟨k', _, hv', rfl⟩, hcol⟩; rw [hpt_col] at hcol
              obtain rfl := blockStart_strictMono.injective (w.enum_injective (hc_inj hcol).1)
              exact ⟨⟨_, hv'⟩, rfl⟩)
      obtain ⟨i, -, e, he_mono, he_mem⟩ := hPos (ℐ.sdiff_notMem hE (hFin F hF_fin)) 0 (j + 1)
      rcases hEw (he_mem 0).1.1 with ⟨k, _, _, he0_eq⟩
      have hi_eq : i = c (w.enum (blockStart k)) (w.enum (blockStart k + k + 2)) := by
        rw [← (he_mem 0).2, he0_eq, hpt_col]
      have hk₀ : k₀ ≤ k := by_contra fun hlt ↦ (he_mem 0).1.2
        (Set.mem_biUnion (Finset.mem_range.mpr (lt_of_not_ge hlt))
          ⟨hEw (he_mem 0).1.1, (he_mem 0).2.trans hi_eq⟩)
      have hall_k (t : Fin (j + 1)) : ∃ u : Fin (k + 1), e t = pt (w.enum (blockStart k))
          (w.enum (blockStart k + k + 2))
          ⟨w.enum (blockStart k + 1 + u.1), w.enum_lt_enum.mpr (by omega)⟩ := by
        obtain ⟨k', u, hvu, het⟩ := hEw (he_mem t).1.1
        obtain rfl : k' = k := blockStart_strictMono.injective (w.enum_injective (hc_inj (by
          rw [← hpt_col _ _ ⟨_, hvu⟩, ← het, (he_mem t).2, hi_eq])).1)
        exact ⟨u, het⟩
      choose u hu using hall_k
      refine ⟨k, hk₀, u, fun t₁ t₂ ht ↦ Fin.lt_def.mpr (by
        have hlt_row : row (e t₁) < row (e t₂) := he_mono ht
        rw [hu t₁, hu t₂] at hlt_row
        have := w.enum_lt_enum.mp ((hpt_mono _ _).lt_iff_lt.mp hlt_row); omega),
        fun t ↦ (hu t) ▸ (he_mem t).1.1⟩
    let kSeq : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun j kj ↦ (hstep (kj + 1) (j + 1)).choose
    have hr_ex : ∀ j : ℕ, ∃ r : Fin (j + 1) → Fin (kSeq j + 1), StrictMono r ∧
        ∀ t : Fin (j + 1), pt (w.enum (blockStart (kSeq j)))
          (w.enum (blockStart (kSeq j) + kSeq j + 2))
          ⟨w.enum (blockStart (kSeq j) + 1 + (r t).1), w.enum_lt_enum.mpr (by omega)⟩ ∈ E
      | 0 => (hstep 0 0).choose_spec.2
      | j + 1 => (hstep (kSeq j + 1) (j + 1)).choose_spec.2
    let rSeq := fun j ↦ (hr_ex j).choose
    obtain ⟨y, hy_cube, hy_enum⟩ := exists_infSubCube_of_blockChoices w
      (fun j ↦ blockStart (kSeq j)) (fun j ↦ blockStart (kSeq j) + kSeq j + 2)
      (fun j t ↦ blockStart (kSeq j) + 1 + (rSeq j t).1) (fun _ ↦ by omega)
      (fun j t₁ t₂ ht ↦ by
        have : (rSeq j t₁).1 < (rSeq j t₂).1 := (hr_ex j).choose_spec.1 ht; dsimp; omega)
      (fun j ↦ by have := (rSeq j (Fin.last j)).isLt; omega)
      (fun j ↦ by
        have := blockStart_succ (kSeq j)
        have : blockStart (kSeq j + 1) ≤ blockStart (kSeq (j + 1)) :=
          blockStart_strictMono.monotone
            (Nat.lt_of_succ_le (hstep (kSeq j + 1) (j + 1)).choose_spec.1)
        omega)
    refine ⟨y, hy_cube, ?_⟩
    rintro _ ⟨j, t, hv, rfl⟩; obtain ⟨hm, hN, ht⟩ := hy_enum j
    rw [hpt_congr hm hN (ht t) (r₁ := ⟨y.enum (blockStart j + 1 + t.1), hv⟩)
      (r₂ := ⟨w.enum (blockStart (kSeq j) + 1 + (rSeq j t).1), w.enum_lt_enum.mpr (by omega)⟩)]
    exact (hr_ex j).choose_spec.2 t
  have hClaim2 (w : Descriptive.InfSubNat) (x : S → Bool) (hx𝒜 : x ∈ 𝒜)
      (hwx : edBlockSet w ⊆ boolToSet x) :
      ∃ y ∈ Descriptive.infSubCube w,
        edBlockSet y ∩ boolToSet x ∉ ℐ ∧ edBlockSet y \ boolToSet x ∉ ℐ := by
    have hx_notSeq (m : ℕ) : boolToSet x ∩ A' m ∈ ℐ := by
      refine ℐ.subset_mem (Set.inter_subset_inter_right _ Set.sdiff_subset)
        (hMad.isIdealAlmostDisjoint.inter_mem_ideal hx𝒜 (seq m).2 ?_)
      rintro rfl
      refine hBlock_notMem w ((Set.inter_eq_left.mpr hwx) ▸ hInter_seq m (hBlock_sub_A' w)
        (hFin _ (((Finset.range (m + 1)).finite_toSet.biUnion fun k _ ↦
          Set.finite_range (pt (w.enum (blockStart k))
            (w.enum (blockStart k + k + 2)))).subset ?_)))
      rintro _ ⟨⟨k, r, hv, rfl⟩, hsA⟩
      have hm_eq : w.enum (blockStart k) = m := by_contra fun hne ↦
        Set.disjoint_left.mp (hA'_disj hne) (hpt_mem _ _ _) hsA
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((blockStart_strictMono.id_le k).trans (hm_eq ▸ w.le_enum _)))) ⟨⟨_, hv⟩, rfl⟩
    let BProp (j mIdx nIdx : ℕ) (vIdx : Fin (j + 1) → ℕ) : Prop :=
      mIdx < vIdx 0 ∧ StrictMono vIdx ∧ vIdx (Fin.last j) < nIdx ∧
      ∀ t : Fin (j + 1), ∃ hv : w.enum (vIdx t) < w.enum nIdx,
        (j % 2 = 0 → pt (w.enum mIdx) (w.enum nIdx) ⟨w.enum (vIdx t), hv⟩ ∈ boolToSet x) ∧
        (j % 2 = 1 → pt (w.enum mIdx) (w.enum nIdx) ⟨w.enum (vIdx t), hv⟩ ∉ boolToSet x)
    have hstep2 (b j : ℕ) : ∃ nIdx mIdx : ℕ, ∃ vIdx : Fin (j + 1) → ℕ,
        b ≤ mIdx ∧ BProp j mIdx nIdx vIdx := by
      by_cases hj : j % 2 = 0
      · let k := max j b; have hk1 : j ≤ k := le_max_left j b
        exact ⟨blockStart k + k + 2, blockStart k, fun t ↦ blockStart k + 1 + t.1,
          (le_max_right j b).trans (blockStart_strictMono.id_le k),
          by dsimp; omega, fun _ _ h ↦ by dsimp; have := Fin.lt_def.mp h; omega,
          by simp [Fin.last]; omega,
          fun t ↦ ⟨w.enum_lt_enum.mpr (by dsimp; have := t.isLt; omega),
            fun _ ↦ hwx ⟨k, ⟨t.1, by have := t.isLt; omega⟩,
              w.enum_lt_enum.mpr (by have := t.isLt; omega), rfl⟩, fun h1 ↦ by omega⟩⟩
      · have hj1 : j % 2 = 1 := by omega
        classical
        let m := w.enum b; obtain ⟨M, K, hMK⟩ := hBound (hx_notSeq m)
        let tot := j + 1 + K; let nIdx := b + 1 + tot + M; let N := w.enum nIdx
        obtain ⟨hfin, hcard⟩ := hMK (c m N)
          ((Nat.le_trans (by omega) (w.le_enum nIdx)).trans (hle_c m N))
        let cand := Finset.Ico (b + 1) (b + 1 + tot)
        let u (idx : ℕ) : S := if h : w.enum idx < N then pt m N ⟨w.enum idx, h⟩
          else pt m N ⟨0, lt_of_lt_of_le (by omega) (w.le_enum nIdx)⟩
        have hu_eq (idx : ℕ) (hi : idx ∈ cand) :
            ∃ h : w.enum idx < N, u idx = pt m N ⟨w.enum idx, h⟩ :=
          have hlt : w.enum idx < N := w.enum_lt_enum.mpr (by have := Finset.mem_Ico.mp hi; omega)
          ⟨hlt, by simp [u, hlt]⟩
        let good := cand.filter fun idx ↦ u idx ∉ boolToSet x
        let bad := cand.filter fun idx ↦ u idx ∈ boolToSet x
        have hu_inj : Set.InjOn u (bad : Set ℕ) := fun i₁ hi₁ i₂ hi₂ hEq ↦ by
          obtain ⟨_, hEq₁⟩ := hu_eq i₁ (Finset.mem_filter.mp hi₁).1
          obtain ⟨_, hEq₂⟩ := hu_eq i₂ (Finset.mem_filter.mp hi₂).1
          rw [hEq₁, hEq₂] at hEq; exact w.enum_injective (hpt_eq_iff hEq).2.2
        have hbad_le : bad.card ≤ K := by
          rw [← Set.ncard_coe_finset bad, ← hu_inj.ncard_image]
          refine (Set.ncard_le_ncard ?_ hfin).trans hcard
          rintro _ ⟨idx, hidx, rfl⟩
          obtain ⟨_, hEq⟩ := hu_eq idx (Finset.mem_filter.mp hidx).1
          have hmem := (Finset.mem_filter.mp hidx).2
          rw [hEq] at hmem ⊢; exact ⟨⟨hmem, hpt_mem m N _⟩, hpt_col m N _⟩
        have hgood_card : j + 1 ≤ (good : Set ℕ).ncard := by
          have hsum :=
            Finset.card_filter_add_card_filter_not (s := cand) (fun i ↦ u i ∈ boolToSet x)
          have hcand : cand.card = j + 1 + K := by simp [cand, tot]
          change bad.card + good.card = cand.card at hsum; rw [Set.ncard_coe_finset]; omega
        obtain ⟨vIdx, hv_mono, hv_mem⟩ :=
          exists_strictMono_mem_of_le_ncard good.finite_toSet hgood_card
        have hv_ico (t) : b + 1 ≤ vIdx t ∧ vIdx t < b + 1 + tot :=
          Finset.mem_Ico.mp (Finset.mem_filter.mp (hv_mem t)).1
        refine ⟨nIdx, b, vIdx, le_rfl, (hv_ico 0).1, hv_mono,
          by have := (hv_ico (Fin.last j)).2; omega, fun t ↦ ?_⟩
        obtain ⟨hlt, hEq⟩ := hu_eq (vIdx t) (Finset.mem_filter.mp (hv_mem t)).1
        have hnot : u (vIdx t) ∉ boolToSet x := (Finset.mem_filter.mp (hv_mem t)).2
        rw [hEq] at hnot; exact ⟨hlt, fun h0 ↦ by omega, fun _ ↦ hnot⟩
    let bSeq : ℕ → ℕ := Nat.rec 0 fun j b ↦ (hstep2 b j).choose + 1
    let nIdx (j : ℕ) := (hstep2 (bSeq j) j).choose
    let mIdx (j : ℕ) := (hstep2 (bSeq j) j).choose_spec.choose
    let vIdx (j : ℕ) := (hstep2 (bSeq j) j).choose_spec.choose_spec.choose
    have hSpec (j : ℕ) : bSeq j ≤ mIdx j ∧ BProp j (mIdx j) (nIdx j) (vIdx j) :=
      (hstep2 (bSeq j) j).choose_spec.choose_spec.choose_spec
    obtain ⟨y, hy_cube, hy_enum⟩ := exists_infSubCube_of_blockChoices w mIdx nIdx vIdx
      (fun j ↦ (hSpec j).2.1) (fun j ↦ (hSpec j).2.2.1) (fun j ↦ (hSpec j).2.2.2.1)
      (fun j ↦ (hSpec (j + 1)).1)
    have hpar : ∀ (j : ℕ) (t : Fin (j + 1)),
        let hv : y.enum (blockStart j + 1 + t.1) < y.enum (blockStart j + j + 2) :=
          y.enum_lt_enum.mpr (by omega)
        let s := pt (y.enum (blockStart j)) (y.enum (blockStart j + j + 2))
          ⟨y.enum (blockStart j + 1 + t.1), hv⟩
        s ∈ edBlockSet y ∧ (j % 2 = 0 → s ∈ boolToSet x) ∧ (j % 2 = 1 → s ∉ boolToSet x) := by
      intro j t; obtain ⟨hm, hN, ht⟩ := hy_enum j; obtain ⟨hv, h0, h1⟩ := (hSpec j).2.2.2.2 t
      have hEq := hpt_congr hm hN (ht t)
        (r₁ := ⟨y.enum (blockStart j + 1 + t.1), y.enum_lt_enum.mpr (by omega)⟩)
        (r₂ := ⟨w.enum (vIdx j t), hv⟩)
      exact ⟨⟨j, t, _, rfl⟩, fun h ↦ hEq ▸ h0 h, fun h ↦ hEq ▸ h1 h⟩
    refine ⟨y, hy_cube,
      hnotMem_of_blocks y (edBlockSet y ∩ boolToSet x) fun K ↦ ⟨2 * K, by omega, fun t ↦
        let ⟨h1, h2, _⟩ := hpar (2 * K) t; ⟨_, h1, h2 (by omega)⟩⟩,
      hnotMem_of_blocks y (edBlockSet y \ boolToSet x) fun K ↦ ⟨2 * K + 1, by omega, fun t ↦
        let ⟨h1, _, h3⟩ := hpar (2 * K + 1) t; ⟨_, h1, h3 (by omega)⟩⟩⟩
  obtain ⟨eS, heS⟩ := exists_surjective_nat S
  let Q : Set (Descriptive.InfSubNat × (S → Bool)) := ⋂ n : ℕ,
    (fun p : Descriptive.InfSubNat × (S → Bool) ↦ (edBlockMap p.1 (eS n), p.2 (eS n))) ⁻¹'
      {q : Bool × Bool | q.1 = true → q.2 = true}
  have hQ : Γ Q := hΓ.iInter_mem fun n ↦ hΓ.preimage_mem
    (((continuous_apply (eS n)).comp (hcont_block.comp continuous_fst)).prodMk
      ((continuous_apply (eS n)).comp continuous_snd))
    (hΓ.clopen_mem (isClopen_discrete _))
  let P : Set Descriptive.InfSubNat := {z | ∃ x ∈ 𝒜, edBlockSet z ⊆ boolToSet x}
  have hP_eq : Prod.fst '' ((Set.univ ×ˢ 𝒜) ∩ Q) = P := by
    ext z
    constructor
    · rintro ⟨⟨_, x⟩, ⟨⟨_, hx⟩, hs⟩, rfl⟩
      refine ⟨x, hx, fun s h ↦ ?_⟩
      obtain ⟨n, rfl⟩ := heS s
      exact mem_boolToSet_iff.mpr (Set.mem_iInter.mp hs n ((setToBool_eq_true_iff _ _).mpr h))
    · rintro ⟨x, hx, hs⟩
      refine ⟨(z, x), ⟨⟨trivial, hx⟩, Set.mem_iInter.mpr fun n ↦ ?_⟩, rfl⟩
      exact show edBlockMap z (eS n) = true → x (eS n) = true from
        fun h ↦ mem_boolToSet_iff.mp (hs ((setToBool_eq_true_iff _ _).mp h))
  have hP : Γ P :=
    hP_eq ▸ hΓ.image_mem continuous_fst (hΓ.inter_mem (hΓ.prod_mem hΓ.univ_mem hΓ𝒜) hQ)
  obtain ⟨w, hw⟩ := hasRamseyProperty_iff.mp ((pointclassHasRamseyProperty_iff.mp hR) P hP)
  obtain ⟨x, hx𝒜, hwx⟩ := hMad.exists_inter_notMem (hBlock_notMem w)
  obtain ⟨w₁, hw₁, hw₁x⟩ := hClaim1 w (edBlockSet w ∩ boolToSet x) Set.inter_subset_left hwx
  rcases hw with hsub | hdisj
  · obtain ⟨y, hy, hy1, hy2⟩ := hClaim2 w₁ x hx𝒜 (hw₁x.trans Set.inter_subset_right)
    have hy_mem : y ∈ Descriptive.infSubCube w := Descriptive.mem_infSubCube_iff.mpr
      ((Descriptive.mem_infSubCube_iff.mp hy).trans (Descriptive.mem_infSubCube_iff.mp hw₁))
    obtain ⟨x', hx'𝒜, hyx'⟩ := hsub hy_mem
    have hne : x' ≠ x := fun hEq ↦ hy2 (ℐ.subset_mem
      (Set.sdiff_subset_iff.mpr (Set.subset_union_of_subset_left (hEq ▸ hyx') ∅)) ℐ.empty_mem)
    exact hy1 (ℐ.subset_mem (Set.inter_subset_inter_left _ hyx')
      (hMad.isIdealAlmostDisjoint.inter_mem_ideal hx'𝒜 hx𝒜 hne))
  · exact Set.disjoint_left.mp hdisj hw₁ ⟨x, hx𝒜, hw₁x.trans Set.inter_subset_right⟩

/-- **Theorem 3(3) (`mybibtex.tex:170`, `𝓔𝓓`-MAD)**: if `Γ` is a good pointclass and every set
in `Γ` has the Ramsey property, then there is no Dedekind-infinite `edIdeal`-MAD family in `Γ`. -/
theorem no_dedekindInfinite_edMadFamily_of_ramsey {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    (hR : PointclassHasRamseyProperty Γ) (𝒜 : Set (ℕ × ℕ → Bool))
    (hInf : IsDedekindInfinite 𝒜) (hMad : IsIdealMadFamily edIdeal 𝒜) : ¬ Γ 𝒜 := fun hΓ𝒜 ↦
  no_dedekindInfinite_idealMad_of_ramsey_aux (col := Prod.fst) (row := Prod.snd)
    (fun _ hF ↦ finite_mem_edIdeal hF)
    (fun {E} hE M N ↦ by
      rw [mem_edIdeal_iff] at hE; push Not at hE; obtain ⟨i, hiM, hi⟩ := hE M N
      let J : Set ℕ := {j : ℕ | (i, j) ∈ E}
      by_cases hJ : J.Infinite
      · exact ⟨i, hiM, fun r ↦ (i, Nat.nth (· ∈ J) r.1),
          fun _ _ h ↦ Nat.nth_strictMono hJ (Fin.lt_def.mp h),
          fun r ↦ ⟨Nat.nth_mem_of_infinite hJ r.1, rfl⟩⟩
      · have hJfin : J.Finite := Set.not_infinite.mp hJ
        obtain ⟨f, hf_mono, hf_mem⟩ := exists_strictMono_mem_of_le_ncard hJfin (hi hJfin).le
        exact ⟨i, hiM, fun r ↦ (i, f r), hf_mono, fun r ↦ ⟨hf_mem r, rfl⟩⟩)
    (fun {B} hB ↦ by
      obtain ⟨M, K, hMK⟩ := mem_edIdeal_iff.mp hB; refine ⟨M, K, fun i hi ↦ ?_⟩
      obtain ⟨hfin, hcard⟩ := hMK i hi
      have hEq : {s : ℕ × ℕ | s ∈ B ∧ s.1 = i} = Prod.mk i '' {j : ℕ | (i, j) ∈ B} := by
        ext ⟨a, b⟩; exact ⟨by rintro ⟨hb, rfl⟩; exact ⟨b, hb, rfl⟩,
          fun ⟨j, hj, h⟩ ↦ let ⟨rfl, rfl⟩ := Prod.mk.inj h; ⟨hj, rfl⟩⟩
      rw [hEq, Set.ncard_image_of_injective _ (Prod.mk_right_injective i)]
      exact ⟨hfin.image (Prod.mk i), hcard⟩)
    hΓ hR hInf hMad hΓ𝒜

/-- **Theorem 3(3) (`mybibtex.tex:170`, `𝓔𝓓_fin`-MAD)**: if `Γ` is a good pointclass and every set
in `Γ` has the Ramsey property, then there is no Dedekind-infinite `edFinIdeal`-MAD family in
`Γ`. -/
theorem no_dedekindInfinite_edFinMadFamily_of_ramsey {Γ : Pointclass.{0}}
    (hΓ : IsGoodPointclass Γ) (hR : PointclassHasRamseyProperty Γ)
    (𝒜 : Set (UnderDiag → Bool)) (hInf : IsDedekindInfinite 𝒜)
    (hMad : IsIdealMadFamily edFinIdeal 𝒜) : ¬ Γ 𝒜 := fun hΓ𝒜 ↦
  no_dedekindInfinite_idealMad_of_ramsey_aux (col := fun p ↦ p.1.1) (row := fun p ↦ p.1.2)
    (fun _ hF ↦ finite_mem_edFinIdeal hF)
    (fun {E} hE M N ↦ by
      rw [mem_edFinIdeal_iff] at hE; push Not at hE; obtain ⟨i, hi⟩ := hE (max M N)
      let J : Set ℕ := {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ E}
      have hJfin : J.Finite := finite_fiber_underDiag E i
      have hJcard : J.ncard ≤ i + 1 :=
        (Set.ncard_le_ncard (s := J) (t := (Finset.range (i + 1) : Set ℕ))
          (fun j ⟨h, _⟩ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (Finset.range (i + 1)).finite_toSet).trans_eq
          (by rw [Set.ncard_coe_finset, Finset.card_range])
      have hiM : M ≤ i := by
        have := le_max_left M N; change max M N < J.ncard at hi; omega
      obtain ⟨f, hf_mono, hf_mem⟩ :=
        exists_strictMono_mem_of_le_ncard hJfin ((le_max_right M N).trans hi.le)
      exact ⟨i, hiM, fun r ↦ ⟨(i, f r), (hf_mem r).choose⟩, hf_mono,
        fun r ↦ ⟨(hf_mem r).choose_spec, rfl⟩⟩)
    (fun {B} hB ↦ by
      obtain ⟨K, hK⟩ := mem_edFinIdeal_iff.mp hB; refine ⟨0, K, fun i _ ↦ ?_⟩
      have hEq : Subtype.val '' {s : UnderDiag | s ∈ B ∧ s.1.1 = i} =
          Prod.mk i '' {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ B} := by
        ext ⟨a, b⟩; exact ⟨fun ⟨⟨⟨_, b'⟩, hle⟩, ⟨hb, ha⟩, h⟩ ↦
          let ⟨rfl, rfl⟩ := Prod.mk.inj h; by cases ha; exact ⟨b', ⟨hle, hb⟩, rfl⟩,
          fun ⟨j, ⟨hj, hb⟩, h⟩ ↦ let ⟨rfl, rfl⟩ := Prod.mk.inj h; ⟨⟨(i, j), hj⟩, ⟨hb, rfl⟩, rfl⟩⟩
      refine ⟨(Set.finite_image_iff Subtype.val_injective.injOn).mp
          (hEq ▸ (finite_fiber_underDiag B i).image _), ?_⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hEq,
        Set.ncard_image_of_injective _ (Prod.mk_right_injective i)]
      exact hK i)
    hΓ hR hInf hMad hΓ𝒜

private lemma analyticSet_hasRamseyProperty :
    PointclassHasRamseyProperty
      (fun {X} [TopologicalSpace X] ↦ @MeasureTheory.AnalyticSet X _) := by
  rw [pointclassHasRamseyProperty_iff]; intro A hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨_, hAne⟩
  · exact hasRamseyProperty_empty
  · obtain ⟨γ, _, _, g, hg, rfl⟩ := MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp hA
    rcases hAne with ⟨z₀, rfl⟩; have _ : Nonempty γ := ⟨z₀⟩
    obtain ⟨e, he_cont, he_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
    let f : (ℕ → ℕ) → Descriptive.InfSubNat := g ∘ e; have hf_cont : Continuous f := hg.comp he_cont
    rw [← he_surj.range_comp g]
    let P (s : List ℕ) : Set Descriptive.InfSubNat := closure (f '' PiNat.wordCylinder s)
    have hEq : Set.range f = Descriptive.suslinKernel P := by
      ext x; simp only [Set.mem_range, Descriptive.mem_suslinKernel_iff, P]
      refine ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun n ↦ subset_closure ⟨α, ?_, hα⟩⟩,
        fun ⟨α, hα⟩ ↦ ⟨α, by_contra fun hne ↦ ?_⟩⟩
      · rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]; exact PiNat.self_mem_cylinder α n
      · obtain ⟨U, V, hU, hV, hxU, hfV, hdisj⟩ := t2_separation (Ne.symm hne)
        obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp (hV.preimage hf_cont) α hfV
        let n := I.sup id + 1
        have hsub : closure (f '' PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i)) ⊆ Uᶜ :=
          (isClosed_compl_iff.mpr hU).closure_subset_iff.mpr <| by
            rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
            rintro _ ⟨β, hβ, rfl⟩
            exact Set.disjoint_right.mp hdisj (hIsub fun i hi ↦ by
              rw [PiNat.mem_cylinder_iff.mp hβ i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
              exact (hu i hi).2)
        exact hsub (hα n) hxU
    exact hasRamseyProperty_of_isCompletelyRamsey
      (Descriptive.isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology.mpr
        (hEq ▸ @Descriptive.baireMeasurableSet_suslinKernel Descriptive.InfSubNat
          Descriptive.InfSubNat.ellentuckTopology P fun _ ↦
          @BaireMeasurableSet.of_compl _ Descriptive.InfSubNat.ellentuckTopology _
            (@IsOpen.baireMeasurableSet _ Descriptive.InfSubNat.ellentuckTopology _
              (@IsClosed.isOpen_compl _ Descriptive.InfSubNat.ellentuckTopology _
                (isClosed_closure.mono
                  Descriptive.InfSubNat.ellentuckTopology_le_instTopologicalSpace)))))

/-- **Corollary (`mybibtex.tex:178-179`, analytic `𝓔𝓓`-MAD)**: there is no analytic
`edIdeal`-MAD family. -/
theorem no_analytic_edMadFamily (𝒜 : Set (ℕ × ℕ → Bool))
    (hMad : IsIdealMadFamily edIdeal 𝒜) : ¬ MeasureTheory.AnalyticSet 𝒜 :=
  no_dedekindInfinite_edMadFamily_of_ramsey IsGoodPointclass.isGoodPointclass_analyticSet
    analyticSet_hasRamseyProperty 𝒜 hMad.isDedekindInfinite hMad

/-- **Corollary (`mybibtex.tex:178-179`, analytic `𝓔𝓓_fin`-MAD)**: there is no analytic
`edFinIdeal`-MAD family. -/
theorem no_analytic_edFinMadFamily (𝒜 : Set (UnderDiag → Bool))
    (hMad : IsIdealMadFamily edFinIdeal 𝒜) : ¬ MeasureTheory.AnalyticSet 𝒜 :=
  no_dedekindInfinite_edFinMadFamily_of_ramsey IsGoodPointclass.isGoodPointclass_analyticSet
    analyticSet_hasRamseyProperty 𝒜 hMad.isDedekindInfinite hMad

end Papers.arxiv_2510_17399
