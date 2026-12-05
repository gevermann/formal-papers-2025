module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.SupersolvableSeries

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Properties, Remarks, and Eq. (3.1) Repair for the `E`-Supersolvable Nilpotent Series

Companion module to `SupersolvableSeries.lean` for Section 3.2 of Manuel Ladra and Andrés
Pérez-Rodríguez, *A Frattini theory for evolution algebras*, `arXiv:2507.01935v1`: the lifting
lemma for `prop:nilp_series`/`prop:sumsnil`, iterated right multiplication `iterMulRight`,
Remarks L367 & L370, and the Case-1 counterexample and sharp repair for Eq. (3.1) (`eq:def_n1`,
L352) on `E_2(1, -1, 1)`. All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Lifting lemma and iterated right multiplication -/

section LiftingAndIterMul

variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private lemma supportProj_eq_sum_full [Finite ι] (b : Module.Basis ι K A) (U : Submodule K A)
    (x : A) : supportProj b U x = ∑ i ∈ submoduleSupport b U, b.repr x i • b i := by
  classical
  apply b.repr.injective; ext r; rw [repr_supportProj_apply, map_sum, Finset.sum_apply']
  by_cases hr : r ∈ submoduleSupport b U
  · have hr' : ∃ u ∈ U, r ∈ support b u := mem_submoduleSupport_iff.mp hr
    simp only [hr', ↓reduceIte]; rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hjr; simp [Module.Basis.repr_self, hjr]
    · intro h; exact (h hr).elim
  · have hr' : ¬ ∃ u ∈ U, r ∈ support b u := fun h ↦ hr (mem_submoduleSupport_iff.mpr h)
    simp only [hr', ↓reduceIte]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      simp [Module.Basis.repr_self, show j ≠ r from fun heq ↦ hr (heq ▸ hj)]).symm

private lemma basis_mul_self_mkQ_smul (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (M : Ideal K A) {v : A} (hv : IsStepGenerator b M v) {s : ι} (hs : s ∈ support b v) :
    ∃ t : K, M.mkQ (b s * b s) = t • M.mkQ v := by
  obtain ⟨t, m, hm, hbm⟩ := isStepGenerator_mul_eq_smul_add_mod hv hb
    (Submodule.subset_span ⟨s, hs, rfl⟩) (b s)
  exact ⟨t, by rw [hbm, map_add, map_smul, M.mkQ_apply, (Ideal.mkQ_eq_zero_iff).mpr hm, add_zero]⟩

private lemma mem_submoduleSupport_stepIdeal_of_mul_notMem [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (M : Ideal K A) {v : A} (hv : IsStepGenerator b M v) {r : ι}
    (hr : r ∈ support b v) (hrsq : b r * b r ∉ M) :
    r ∈ submoduleSupport b (stepIdeal b M v hv).toSubmodule := by
  classical
  choose t ht using fun s : support b v ↦ basis_mul_self_mkQ_smul b hb M hv s.2
  have htr : t ⟨r, hr⟩ ≠ 0 := fun h0 ↦ hrsq <| Ideal.mkQ_eq_zero_iff.mp <| by
    rw [ht ⟨r, hr⟩, h0, zero_smul]
  have hsum0 : (∑ s ∈ (support b v).attach, (b.repr v s.1 * b.repr v s.1) * t s) = 0 := by
    have hcalc : M.mkQ (v * v) =
        (∑ s ∈ (support b v).attach, (b.repr v s.1 * b.repr v s.1) * t s) • M.mkQ v := by
      rw [hb.mul_eq_sum_support, map_sum, Finset.sum_smul, ← Finset.sum_attach (support b v)]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, ht s, smul_smul]
    exact (smul_eq_zero.mp (hcalc.symm.trans (Ideal.mkQ_eq_zero_iff.mpr
      ((isStepGenerator_iff b M v).mp hv).2.1))).resolve_right
      (fun h ↦ ((isStepGenerator_iff b M v).mp hv).1 (Ideal.mkQ_eq_zero_iff.mp h))
  have hex : ∃ s : support b v, s.1 ≠ r ∧ t s ≠ 0 := by
    by_contra hall; push Not at hall
    have hsingle : (∑ s ∈ (support b v).attach, (b.repr v s.1 * b.repr v s.1) * t s) =
        (b.repr v r * b.repr v r) * t ⟨r, hr⟩ := by
      rw [Finset.sum_eq_single ⟨r, hr⟩]
      · intro s _ hs; rw [hall s (Subtype.coe_ne_coe.mpr hs), mul_zero]
      · intro h; exact (h (Finset.mem_attach _ _)).elim
    exact mul_ne_zero (mul_ne_zero (mem_support_iff.mp hr) (mem_support_iff.mp hr)) htr
      (hsingle.symm.trans hsum0)
  obtain ⟨⟨r', hr'⟩, hr'ne, htr'⟩ := hex
  let z : A := (b.repr v r' * t ⟨r', hr'⟩) • b r - (b.repr v r * t ⟨r, hr⟩) • b r'
  have hz : z ∈ stepIdeal b M v hv := (mem_stepIdeal_iff b hb M v hv).mpr
    ⟨Submodule.mem_sup_left (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r', hr', rfl⟩))), by
    rw [← Ideal.mkQ_eq_zero_iff, sub_mul, smul_mul_assoc, smul_mul_assoc, hb.comm (b r) v,
      hb.comm (b r') v, hb.mul_basis_eq_smul_mul_self v r, hb.mul_basis_eq_smul_mul_self v r',
      map_sub, map_smul, map_smul, map_smul, map_smul, ht ⟨r, hr⟩, ht ⟨r', hr'⟩,
      smul_smul, smul_smul, smul_smul, smul_smul, ← sub_smul]
    rw [show b.repr v r' * t ⟨r', hr'⟩ * b.repr v r * t ⟨r, hr⟩ -
      b.repr v r * t ⟨r, hr⟩ * b.repr v r' * t ⟨r', hr'⟩ = 0 by ring, zero_smul]⟩
  refine mem_submoduleSupport_iff.mpr ⟨z, hz, mem_support_iff.mpr ?_⟩
  simp only [z, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (fun h ↦ hr'ne h.symm),
    mul_one, mul_zero, sub_zero]
  exact mul_ne_zero (mem_support_iff.mp hr') htr'

private lemma support_eq_of_stepGenerator_common_nonann [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (M : Ideal K A) {v₁ v₂ : A} (hv₁ : IsStepGenerator b M v₁)
    (hv₂ : IsStepGenerator b M v₂) {r : ι} (hr₁ : r ∈ support b v₁) (hr₂ : r ∈ support b v₂)
    (hrsq : b r * b r ∉ M) : support b v₁ = support b v₂ := by
  classical
  obtain ⟨t₁, ht₁⟩ := basis_mul_self_mkQ_smul b hb M hv₁ hr₁
  obtain ⟨t₂, ht₂⟩ := basis_mul_self_mkQ_smul b hb M hv₂ hr₂
  have ht₂0 : t₂ ≠ 0 := fun h0 ↦ hrsq (Ideal.mkQ_eq_zero_iff.mp (by rw [ht₂, h0, zero_smul]))
  have ht₁0 : t₁ ≠ 0 := fun h0 ↦ hrsq (Ideal.mkQ_eq_zero_iff.mp (by rw [ht₁, h0, zero_smul]))
  have hdiff : v₂ - (t₂⁻¹ * t₁) • v₁ ∈ M := by
    rw [← Ideal.mkQ_eq_zero_iff, map_sub, map_smul, ← smul_smul, ← ht₁, ht₂,
      inv_smul_smul₀ ht₂0, sub_self]
  have hsupp0 : support b (v₂ - (t₂⁻¹ * t₁) • v₁) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
      have hsM : s ∈ submoduleSupport b M.toSubmodule := mem_submoduleSupport_iff.mpr ⟨_, hdiff, hs⟩
      rcases Finset.mem_union.mp (support_sub_subset b _ _ hs) with hs2 | hs1
      · exact Finset.disjoint_left.mp hv₂.disjoint_support hs2 hsM
      · exact Finset.disjoint_left.mp hv₁.disjoint_support (support_smul_subset b _ _ hs1) hsM
  have hveq : v₂ = (t₂⁻¹ * t₁) • v₁ := sub_eq_zero.mp ((support_eq_empty_iff (b := b)).mp hsupp0)
  rw [hveq, support_smul b (mul_ne_zero (inv_ne_zero ht₂0) ht₁0)]

private lemma exists_stepGenerator_mem_support_of_mem_step [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (M : Ideal K A) {j : ι}
    (hjN : j ∈ submoduleSupport b (supersolvableStep b M).toSubmodule)
    (hjM : j ∉ submoduleSupport b M.toSubmodule) :
    ∃ v : A, IsStepGenerator b M v ∧ j ∈ support b v := by
  obtain ⟨x, hxN, hjx⟩ := mem_submoduleSupport_iff.mp hjN
  let U : Set ι := {i : ι | i ∈ submoduleSupport b M.toSubmodule ∨
    ∃ v : A, IsStepGenerator b M v ∧ i ∈ support b v}
  have hM_le : M.toSubmodule ≤ Submodule.span K (b '' U) := fun u hu ↦
    (mem_span_image_iff_support_subset b U u).mpr fun r hr ↦
      Or.inl (mem_submoduleSupport_iff.mpr ⟨u, hu, hr⟩)
  have hN_le : (supersolvableStep b M).toSubmodule ≤ Submodule.span K (b '' U) := by
    rw [supersolvableStep_def, Ideal.toSubmodule_sup, Ideal.toSubmodule_sSup]
    refine sup_le hM_le (iSup₂_le fun _ ⟨v, hv, hEq⟩ ↦ ?_); subst hEq; intro y hy
    rcases Submodule.mem_sup.mp ((mem_stepIdeal_iff b hb M v hv).mp hy).1 with ⟨z, hz, m, hm, rfl⟩
    rw [mem_span_image_iff_support_subset] at hz
    exact Submodule.add_mem _ ((mem_span_image_iff_support_subset b U z).mpr
      fun r hr ↦ Or.inr ⟨v, hv, hz hr⟩) (hM_le hm)
  exact ((mem_span_image_iff_support_subset b U x).mp (hN_le hxN) hjx).resolve_left hjM

private lemma supportProj_mem_step_of_forall_mul_mem [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (M : Ideal K A) {w : A} (hπM : supportProj b M.toSubmodule w ∈ M)
    (hwv_mem : ∀ v : A, IsStepGenerator b M v → w * v ∈ M) :
    supportProj b (supersolvableStep b M).toSubmodule w ∈ supersolvableStep b M := by
  classical
  let N := supersolvableStep b M
  have hMN : M ≤ N := by dsimp only [N]; rw [supersolvableStep_def]; exact le_sup_left
  have hbj_mem : ∀ j : ι, j ∉ submoduleSupport b M.toSubmodule → b j * b j ∈ M → b j ∈ N :=
    fun j hjM hsq ↦ by
      have hgen : IsStepGenerator b M (b j) := (isStepGenerator_iff_disjoint b M (b j)).mpr
        ⟨fun h ↦ hjM (mem_submoduleSupport_iff.mpr ⟨b j, h, by simp⟩), hsq,
         by rw [support_basis]; exact Finset.disjoint_singleton_left.mpr hjM,
         (hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule).mpr fun x hx a ↦ by
           rcases Submodule.mem_sup.mp hx with ⟨y, hy, m, hm, rfl⟩
           rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
           rw [add_mul, smul_mul_assoc, hb.comm (b j) a, hb.mul_basis_eq_smul_mul_self]
           exact Submodule.mem_sup_right
             (M.add_mem (M.smul_mem _ (M.smul_mem _ hsq)) (M.mul_mem_right hm a))⟩
      exact stepIdeal_le_supersolvableStep b M (b j) hgen (mem_stepIdeal_self b hb M (b j) hgen)
  let SM := submoduleSupport b M.toSubmodule; let SN := submoduleSupport b N.toSubmodule
  let Sann := SN.filter (fun j ↦ j ∉ SM ∧ b j * b j ∈ M)
  let Sna := SN.filter (fun j ↦ j ∉ SM ∧ b j * b j ∉ M)
  have hSM_sub : SM ⊆ SN := fun j hj ↦ by
    obtain ⟨u, hu, hju⟩ := mem_submoduleSupport_iff.mp hj
    exact mem_submoduleSupport_iff.mpr ⟨u, hMN hu, hju⟩
  have hex_v : ∀ j ∈ Sna, ∃ v : A, IsStepGenerator b M v ∧ j ∈ support b v := fun j hj ↦
    exists_stepGenerator_mem_support_of_mem_step b hb M (Finset.mem_filter.mp hj).1
      (Finset.mem_filter.mp hj).2.1
  let vj : ∀ j ∈ Sna, A := fun j hj ↦ (hex_v j hj).choose
  have hvj_gen : ∀ j (hj : j ∈ Sna), IsStepGenerator b M (vj j hj) :=
    fun j hj ↦ (hex_v j hj).choose_spec.1
  let T : ι → Finset ι := fun j ↦
    if hj : j ∈ Sna then (support b (vj j hj)).filter (fun r ↦ b r * b r ∉ M) else ∅
  have hT_sub : ∀ j ∈ Sna, T j ⊆ Sna := fun j hj r hr ↦ by
    simp only [T, hj, ↓reduceDIte, Finset.mem_filter] at hr
    obtain ⟨z, hz, hzr⟩ := mem_submoduleSupport_iff.mp
      (mem_submoduleSupport_stepIdeal_of_mul_notMem b hb M (hvj_gen j hj) hr.1 hr.2)
    exact Finset.mem_filter.mpr
      ⟨mem_submoduleSupport_iff.mpr
        ⟨z, stepIdeal_le_supersolvableStep b M _ (hvj_gen j hj) hz, hzr⟩,
       Finset.disjoint_left.mp (hvj_gen j hj).disjoint_support hr.1, hr.2⟩
  have hT_mem_N : ∀ j ∈ Sna, (∑ r ∈ T j, b.repr w r • b r) ∈ N := fun j hj ↦ by
    let v := vj j hj; have hv := hvj_gen j hj
    have htot : (∑ r ∈ support b v, b.repr w r • b r) ∈ N :=
      stepIdeal_le_supersolvableStep b M v hv ((mem_stepIdeal_iff b hb M v hv).mpr
        ⟨Submodule.mem_sup_left (Submodule.sum_mem _ fun r hr ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)), by
          have hmul : (∑ r ∈ support b v, b.repr w r • b r) * v = w * v := by
            rw [Finset.sum_mul, hb.comm w v, hb.mul_eq_sum_support]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [smul_mul_assoc, hb.comm (b r) v, hb.mul_basis_eq_smul_mul_self, smul_smul,
              mul_comm]
          rw [hmul]; exact hwv_mem v hv⟩)
    have hsplit : (∑ r ∈ support b v, b.repr w r • b r) =
        (∑ r ∈ T j, b.repr w r • b r) +
          (∑ r ∈ (support b v).filter (fun r ↦ b r * b r ∈ M), b.repr w r • b r) := by
      simp only [T, hj, ↓reduceDIte, v]; rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    have hpart2 : (∑ r ∈ (support b v).filter (fun r ↦ b r * b r ∈ M), b.repr w r • b r) ∈ N :=
      N.toSubmodule.sum_mem fun r hr ↦ N.smul_mem _ (hbj_mem r
        (Finset.disjoint_left.mp hv.disjoint_support (Finset.mem_filter.mp hr).1)
        (Finset.mem_filter.mp hr).2)
    rw [eq_sub_of_add_eq hsplit.symm]; exact sub_mem htot hpart2
  have hT_disj : ∀ j₁ ∈ Sna, ∀ j₂ ∈ Sna, T j₁ = T j₂ ∨ Disjoint (T j₁) (T j₂) := by
    intro j₁ hj₁ j₂ hj₂; by_cases hne : Disjoint (T j₁) (T j₂)
    · exact Or.inr hne
    · left; rw [Finset.not_disjoint_iff] at hne; obtain ⟨r, hr₁, hr₂⟩ := hne
      simp only [T, hj₁, hj₂, ↓reduceDIte, Finset.mem_filter] at hr₁ hr₂
      simp only [T, hj₁, hj₂, ↓reduceDIte, support_eq_of_stepGenerator_common_nonann b hb M
        (hvj_gen j₁ hj₁) (hvj_gen j₂ hj₂) hr₁.1 hr₂.1 hr₁.2]
  have hSna_eq : (Sna.image T).biUnion id = Sna := by
    ext r; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hr⟩ ↦ hT_sub j hj hr, fun hr ↦ ⟨T r, ⟨r, hr, rfl⟩, by
      simp only [T, hr, ↓reduceDIte, Finset.mem_filter]
      exact ⟨(hex_v r hr).choose_spec.2, (Finset.mem_filter.mp hr).2.2⟩⟩⟩
  have hSna_sum : (∑ r ∈ Sna, b.repr w r • b r) ∈ N := by
    rw [← hSna_eq, Finset.sum_biUnion]
    · refine N.toSubmodule.sum_mem fun A hA ↦ ?_
      rcases Finset.mem_image.mp hA with ⟨j, hj, rfl⟩; exact hT_mem_N j hj
    · intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j₂, hj₂, rfl⟩
      exact (hT_disj j₁ hj₁ j₂ hj₂).resolve_left hAB
  have hSann_sum : (∑ r ∈ Sann, b.repr w r • b r) ∈ N := N.toSubmodule.sum_mem fun r hr ↦
    N.smul_mem _ (hbj_mem r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2)
  have hSN_split : SN = SM ∪ (Sann ∪ Sna) := by
    ext r; simp only [Finset.mem_union, Sann, Sna, Finset.mem_filter]
    exact ⟨fun hr ↦ by by_cases hM : r ∈ SM <;> by_cases hsq : b r * b r ∈ M <;> tauto,
      fun h ↦ by rcases h with hM | ⟨hN, _⟩ | ⟨hN, _⟩; exacts [hSM_sub hM, hN, hN]⟩
  have hd1 : Disjoint SM (Sann ∪ Sna) := Finset.disjoint_left.mpr fun r hrM h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    exacts [(Finset.mem_filter.mp h1).2.1 hrM, (Finset.mem_filter.mp h2).2.1 hrM]
  have hd2 : Disjoint Sann Sna := Finset.disjoint_left.mpr fun r h1 h2 ↦
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  rw [supportProj_eq_sum_full b N.toSubmodule w,
    show submoduleSupport b N.toSubmodule = SN from rfl, hSN_split, Finset.sum_union hd1,
    Finset.sum_union hd2, ← supportProj_eq_sum_full b M.toSubmodule w]
  exact N.add_mem (hMN hπM) (N.add_mem hSann_sum hSna_sum)

/-- Key lifting lemma for `prop:nilp_series` and `prop:sumsnil`: if `π_{N^k(E)}(w) ∉ N^k(E)`, then
there exist `i < k`, a step generator `v` over `N^i(E)`, and `c ≠ 0` such that
`w * v - c • v ∈ N^i(E)`. -/
theorem exists_stepGenerator_mul_nonnilp_of_supportProj_notMem [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {k : ℕ} {w : A}
    (hw : supportProj b (supersolvableSeries b k).toSubmodule w ∉ supersolvableSeries b k) :
    ∃ i < k, ∃ (v : A), IsStepGenerator b (supersolvableSeries b i) v ∧
      v ∈ supersolvableSeries b (i + 1) ∧ v ∉ supersolvableSeries b i ∧
      ∃ c : K, c ≠ 0 ∧ w * v - c • v ∈ supersolvableSeries b i := by
  induction k with
  | zero =>
    exfalso; apply hw
    have h0 : supportProj b (supersolvableSeries b 0).toSubmodule w = 0 := by
      classical
      apply b.repr.injective; ext i; rw [repr_supportProj_apply, map_zero, Finsupp.zero_apply]
      split_ifs with hi
      · rcases hi with ⟨u, hu, hiu⟩
        rw [supersolvableSeries_zero, Ideal.toSubmodule_bot, Submodule.mem_bot] at hu
        simp [hu] at hiu
      · rfl
    rw [h0]; exact (supersolvableSeries b 0).zero_mem
  | succ k ih =>
    let M := supersolvableSeries b k
    by_cases hπM : supportProj b M.toSubmodule w ∈ M
    · by_contra hno; push Not at hno
      have hwv_mem : ∀ v : A, IsStepGenerator b M v → w * v ∈ M := fun v hv ↦ by
        have hmem : v * w ∈ (K ∙ v) ⊔ M.toSubmodule :=
          ((isStepGenerator_iff b M v).mp hv).2.2.2.2 v
            (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton v))) w
        rcases Submodule.mem_sup.mp hmem with ⟨z, hz, m, hm, hzm⟩
        rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
        have hsub : w * v - c • v ∈ M := by rw [hb.comm, ← hzm, add_sub_cancel_left]; exact hm
        by_cases hc : c = 0
        · simpa [hc] using hsub
        · have hv1 : v ∈ supersolvableSeries b (k + 1) := by
            rw [supersolvableSeries_succ]
            exact stepIdeal_le_supersolvableStep b M v hv (mem_stepIdeal_self b hb M v hv)
          exact (hno k (Nat.lt_succ_self k) v hv hv1
            ((isStepGenerator_iff b M v).mp hv).1 c hc hsub).elim
      rw [supersolvableSeries_succ] at hw
      exact hw (supportProj_mem_step_of_forall_mul_mem b hb M hπM hwv_mem)
    · obtain ⟨i, hi, v, hv, hv1, hv0, c, hc, hmul⟩ := ih hπM
      exact ⟨i, Nat.lt_succ_of_lt hi, v, hv, hv1, hv0, c, hc, hmul⟩

/-- Iterated right multiplication `((...(v * w) * w) ... * w)` (`n` factors of `w`). -/
def iterMulRight (w v : A) : ℕ → A
  | 0 => v
  | n + 1 => iterMulRight w v n * w

@[simp, grind =] theorem iterMulRight_zero (w v : A) : iterMulRight w v 0 = v := by
  rw [iterMulRight]

@[simp, grind =] theorem iterMulRight_succ (w v : A) (n : ℕ) :
    iterMulRight w v (n + 1) = iterMulRight w v n * w := by rw [iterMulRight]

theorem iterMulRight_succ_start (w v : A) (n : ℕ) :
    iterMulRight w (v * w) n = iterMulRight w v (n + 1) := by
  induction n with
  | zero => rw [iterMulRight_zero, iterMulRight_succ, iterMulRight_zero]
  | succ n ih => rw [iterMulRight_succ, ih, ← iterMulRight_succ]

omit [SMulCommClass K A A] in
/-- If `v ∉ M`, `c ≠ 0`, and `v * w - c • v ∈ M`, then every iterated right product
`iterMulRight w v n` stays outside `M` (and is nonzero). -/
theorem iterMulRight_notMem_of_mul_sub_smul_mem {M : Ideal K A} {w v : A} {c : K}
    (hv : v ∉ M) (hc : c ≠ 0) (hmul : v * w - c • v ∈ M) (n : ℕ) :
    iterMulRight w v n ∉ M ∧ iterMulRight w v n ≠ 0 := by
  have hmod : ∀ m : ℕ, iterMulRight w v m - c ^ m • v ∈ M := fun m ↦ by
    induction m with
    | zero => simp [M.zero_mem]
    | succ m ih =>
      rw [show iterMulRight w v (m + 1) - c ^ (m + 1) • v =
          (iterMulRight w v m - c ^ m • v) * w + c ^ m • (v * w - c • v) by
        rw [iterMulRight_succ, sub_mul, smul_mul_assoc, smul_sub, smul_smul, pow_succ,
          sub_add_sub_cancel]]
      exact M.add_mem (M.mul_mem_right ih w) (M.smul_mem _ hmul)
  have hnotM : iterMulRight w v n ∉ M := fun hin ↦ hv <| by
    have hcm : c ^ n • v ∈ M := by simpa using sub_mem hin (hmod n)
    simpa [inv_smul_smul₀ (pow_ne_zero n hc)] using M.smul_mem (c ^ n)⁻¹ hcm
  exact ⟨hnotM, fun h0 ↦ hnotM (h0 ▸ M.zero_mem)⟩

end LiftingAndIterMul

/-! ### 2. Remarks L367 & L370 and Case-1 counterexample / repair for Eq. (3.1) -/

section RemarksAndCase1EqDefN1

private def topIdealEquivAux (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A] :
    (⊤ : Ideal K A) ≃ₙₐ[K] A where
  toFun := fun x ↦ x.1
  invFun := fun x ↦ ⟨x, Ideal.mem_top x⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_mul' := fun _ _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

private lemma derivedSeries_two_eq_bot {K B : Type*} [Field K] [NonUnitalNonAssocRing B]
    [Module K B] [FiniteDimensional K B] (hT : IsFamilyT K B) : derivedSeries K B 2 = ⊥ := by
  obtain ⟨_, ⟨m, hm⟩, _, hsq1⟩ := (isFamilyT_iff K B).mp hT
  by_contra hne
  have hle : derivedSeries K B 2 ≤ squareSubmodule K B := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one, mulSubmodule_le_iff]
    exact fun x _ y _ ↦ mul_mem_squareSubmodule x y
  have heq : derivedSeries K B 2 = squareSubmodule K B := Submodule.eq_of_le_of_finrank_le
    hle (by rw [hsq1]; exact Submodule.one_le_finrank_iff.mpr hne)
  have hall : ∀ n ≥ 1, derivedSeries K B n = squareSubmodule K B := fun n hn ↦ by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases n with _ | n
      · exact derivedSeries_one K B
      · rw [derivedSeries_succ, ih (by omega),
          show mulSubmodule K (squareSubmodule K B) (squareSubmodule K B) =
            derivedSeries K B 2 by rw [derivedSeries_succ, derivedSeries_one], heq]
  rcases m with _ | m
  · rw [derivedSeries_zero] at hm
    have hbot : squareSubmodule K B = ⊥ := le_bot_iff.mp (hm ▸ le_top)
    rw [hbot, finrank_bot] at hsq1; omega
  · have hEqm := hall (m + 1) (by omega); rw [hEqm] at hm; rw [hm, finrank_bot] at hsq1; omega

section EqDefN1Repair

variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- **Sharp repair of Eq. (3.1) (`eq:def_n1`, `frattini_evolution.tex:352`)**: over any field `K`
in a finite-dimensional evolution algebra, `N^1(E)` equals the sum of `nil(I)` (lifted to `A`)
over basic ideals `I ∈ 𝒯_K` satisfying `supp(I) = supp(I²)`, together with `ann(E)`. -/
theorem eq_def_n1_repaired [Finite ι] (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    supersolvableSeries b 1 =
      (⨆ (I : Ideal K A)
          (hI : IsBasicIdeal b I ∧ IsFamilyT K I ∧
            submoduleSupport b I.toSubmodule =
              submoduleSupport b ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype))),
          mapBasicSubideal b hb hI.1 (nilradical K I)) ⊔ annihilatorIdeal K A := by
  classical
  have : FiniteDimensional K A := Module.Finite.of_basis b
  let g := (⊥ : Ideal K A).liftQ (NonUnitalAlgHom.id K A) fun x hx ↦
    NonAssocAlgebra.Ideal.mem_bot.mp hx
  let e : A ≃ₙₐ[K] (A ⧸ (⊥ : Ideal K A)) :=
    { toFun := (⊥ : Ideal K A).mkQ, invFun := g,
      left_inv := fun x ↦ Ideal.liftQ_mkQ _ _ _ x,
      right_inv := fun y ↦ by obtain ⟨x, rfl⟩ := (⊥ : Ideal K A).mkQ_surjective y
                              exact congrArg (⊥ : Ideal K A).mkQ (Ideal.liftQ_mkQ _ _ _ x),
      map_mul' := fun x y ↦ map_mul _ x y,
      map_add' := fun x y ↦ map_add _ x y,
      map_smul' := fun r x ↦ map_smul _ r x }
  have he_eq : ∀ x : A, e x = (⊥ : Ideal K A).mkQ x := fun _ ↦ rfl
  refine le_antisymm ?_ ?_
  · rw [supersolvableSeries_succ, supersolvableSeries_zero, supersolvableStep_def, bot_sup_eq]
    refine sSup_le fun _ ⟨w, hw, hEq⟩ ↦ ?_; subst hEq
    by_cases hann : (⊥ : Ideal K A).mkQ w ∈ annihilator K (A ⧸ (⊥ : Ideal K A))
    · have hsub : (stepIdeal b ⊥ w hw).toSubmodule ≤
          Submodule.span K (b '' (support b w : Set ι)) := by
        rw [(stepIdeal_eq_span_of_mem_ann b hb ⊥ w hw hann).2, Ideal.toSubmodule_bot, sup_bot_eq]
      have hle_ann : stepIdeal b ⊥ w hw ≤ annihilatorIdeal K A := fun x hx ↦ by
        rw [← Ideal.mem_toSubmodule, toSubmodule_annihilatorIdeal,
          mem_annihilator_iff_support_subset K A b hb]
        intro k hk; refine (EquivLike.injective e) ?_; change e (b k * b k) = e 0
        rw [he_eq, he_eq, map_zero, Ideal.mkQ_eq_zero_iff]
        exact (stepIdeal_eq_span_of_mem_ann b hb ⊥ w hw hann).1 k
          ((mem_span_image_iff_support_subset b _ x).mp (hsub hx) hk)
      exact le_trans hle_ann le_sup_right
    · let J := Ideal.ofMulMem (Submodule.span K (b '' (support b w : Set ι)))
        (fun a x hx ↦ by
          rw [hb.comm]; obtain ⟨c, m, hm, hxm⟩ := isStepGenerator_mul_eq_smul_add_mod hw hb hx a
          rw [NonAssocAlgebra.Ideal.mem_bot] at hm; rw [hxm, hm, add_zero]
          exact Submodule.smul_mem _ c ((mem_span_image_iff_support_subset b _ w).mpr fun _ h ↦ h))
        (fun x hx a ↦ by
          obtain ⟨c, m, hm, hxm⟩ := isStepGenerator_mul_eq_smul_add_mod hw hb hx a
          rw [NonAssocAlgebra.Ideal.mem_bot] at hm; rw [hxm, hm, add_zero]
          exact Submodule.smul_mem _ c ((mem_span_image_iff_support_subset b _ w).mpr fun _ h ↦ h))
      have hJ_sub : J.toSubmodule = Submodule.span K (b '' (support b w : Set ι)) :=
        Ideal.toSubmodule_ofMulMem _ _ _
      have hJ_basic : IsBasicIdeal b J :=
        (isBasicIdeal_iff_eq_span_image b hb J).mpr ⟨(support b w : Set ι), hJ_sub⟩
      let E_w := basicEnvelopeQ b ⊥ w hw
      let heJ : J ≃ₙₐ[K] E_w :=
        { toFun := fun x ↦ ⟨e x.1, by
            rw [← Ideal.mem_toSubmodule, toSubmodule_basicEnvelopeQ b hb, span_mkQ_image_eq_map]
            exact Submodule.mem_map.mpr ⟨x.1, hJ_sub ▸ x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨e.symm y.1, by
            have hy := y.2; rw [← Ideal.mem_toSubmodule, toSubmodule_basicEnvelopeQ b hb,
              span_mkQ_image_eq_map, Submodule.mem_map] at hy
            rcases hy with ⟨x, hx, hxy⟩
            have h1 : e.symm y.1 = x := by
              rw [← e.symm_apply_apply x]; exact congrArg e.symm hxy.symm
            rw [← Ideal.mem_toSubmodule, hJ_sub, h1]; exact hx⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
          map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1)
          map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1) }
      have hT_E : IsFamilyT K E_w := isFamilyT_quotient_of_notMem_ann b hb ⊥ w hw hann
      have hT_J : IsFamilyT K J := (isFamilyT_congr heJ).mpr hT_E
      have hJ_fin : FiniteDimensional K J := inferInstanceAs (FiniteDimensional K J.toSubmodule)
      have hE_fin : FiniteDimensional K E_w := Module.Finite.equiv (toLinearEquiv heJ)
      have hsqJ : (squareSubmodule K J).map (Ideal.homToLinearMap J.subtype) = K ∙ w := by
        have hcomp : (toLinearEquiv e).toLinearMap.comp (Ideal.homToLinearMap J.subtype) =
            (Ideal.homToLinearMap E_w.subtype).comp (toLinearEquiv heJ).toLinearMap :=
          LinearMap.ext fun _ ↦ rfl
        have hmap : ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype)).map
            (toLinearEquiv e).toLinearMap =
            (squareSubmodule K E_w).map (Ideal.homToLinearMap E_w.subtype) := by
          rw [← Submodule.map_comp, hcomp, Submodule.map_comp, squareSubmodule_map heJ]
        have hwQ_ne : (⟨e w, mem_basicEnvelopeQ_w b hb ⊥ w hw⟩ : E_w) ≠ 0 := fun h0 ↦
          ((isStepGenerator_iff b ⊥ w).mp hw).1 (NonAssocAlgebra.Ideal.mem_bot.mpr
            (e.injective (by simpa using congrArg Subtype.val h0)))
        have hsqE : squareSubmodule K E_w = K ∙ ⟨e w, mem_basicEnvelopeQ_w b hb ⊥ w hw⟩ :=
          Submodule.eq_of_le_of_finrank_eq (squareSubmodule_basicEnvelopeQ_le b hb ⊥ w hw)
            (by rw [((isFamilyT_iff K E_w).mp hT_E).2.2.2, finrank_span_singleton hwQ_ne])
        have hmap_w : (K ∙ w).map (toLinearEquiv e).toLinearMap =
            (squareSubmodule K E_w).map (Ideal.homToLinearMap E_w.subtype) := by
          rw [hsqE, Submodule.map_span, Submodule.map_span, Set.image_singleton,
            Set.image_singleton]; rfl
        exact Submodule.map_injective_of_injective (toLinearEquiv e).injective
          (hmap.trans hmap_w.symm)
      have hsupp_eq : submoduleSupport b J.toSubmodule =
          submoduleSupport b ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype)) := by
        rw [hsqJ]; ext i; simp only [mem_submoduleSupport_iff]
        refine ⟨fun ⟨x, hx, hxi⟩ ↦ ⟨w, Submodule.subset_span (Set.mem_singleton w),
            (mem_span_image_iff_support_subset b _ x).mp (hJ_sub ▸ hx) hxi⟩, ?_⟩
        rintro ⟨x, hx, hxi⟩; rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        exact ⟨w, hJ_sub ▸ (mem_span_image_iff_support_subset b _ w).mpr fun _ h ↦ h,
          support_smul_subset b c w hxi⟩
      have hle_nil : stepIdeal b ⊥ w hw ≤ mapBasicSubideal b hb hJ_basic (nilradical K J) := by
        intro x hx
        have hxQ : (⊥ : Ideal K A).mkQ x ∈ (stepQuotientIdeal b ⊥ w hw).toSubmodule := by
          rw [stepQuotientIdeal_def]; exact Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩
        rw [stepIdeal_map_mkQ_of_notMem_ann b hb ⊥ w hw hann, Submodule.mem_map] at hxQ
        rcases hxQ with ⟨yQ, hyQ, hyx⟩
        have hnil_eq : (nilradical K J).mapOfSurjective
            (f := heJ.toNonUnitalAlgHom) heJ.surjective = nilradical K E_w :=
          nilradical_map heJ (th_nilrad_dim1 hT_J)
        have hy_pre : heJ.symm yQ ∈ nilradical K J := by
          have hmem : yQ ∈ (nilradical K J).mapOfSurjective (f := heJ.toNonUnitalAlgHom)
              heJ.surjective := hnil_eq.symm ▸ hyQ
          rcases Ideal.mem_mapOfSurjective.mp hmem with ⟨z, hz, hzy⟩
          exact (heJ.symm_apply_eq.mpr hzy.symm) ▸ hz
        rw [mem_mapBasicSubideal_iff]; refine ⟨heJ.symm yQ, hy_pre, (EquivLike.injective e) ?_⟩
        have h1 : ((heJ.symm yQ : J) : A) = e.symm yQ.1 := rfl
        rw [h1]; exact (e.apply_symm_apply yQ.1).trans hyx
      have hle_sup : mapBasicSubideal b hb hJ_basic (nilradical K J) ≤
          ⨆ (I : Ideal K A) (hI : IsBasicIdeal b I ∧ IsFamilyT K I ∧
            submoduleSupport b I.toSubmodule =
              submoduleSupport b ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype))),
            mapBasicSubideal b hb hI.1 (nilradical K I) :=
        le_iSup₂ (f := fun (I : Ideal K A)
          (hI : IsBasicIdeal b I ∧ IsFamilyT K I ∧
            submoduleSupport b I.toSubmodule =
              submoduleSupport b ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype))) ↦
            mapBasicSubideal b hb hI.1 (nilradical K I)) J ⟨hJ_basic, hT_J, hsupp_eq⟩
      exact le_trans hle_nil (le_trans hle_sup le_sup_left)
  · refine sup_le (iSup₂_le fun I ⟨hIb, hIT, hsupp⟩ ↦ ?_)
      (annihilatorIdeal_le_supersolvableSeries_one b hb)
    have : FiniteDimensional K I := inferInstanceAs (FiniteDimensional K I.toSubmodule)
    have hsq_dim : Module.finrank K ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype)) =
        1 := by
      have hfin := (Submodule.equivMapOfInjective (Ideal.homToLinearMap I.subtype)
        I.subtype_injective (squareSubmodule K I)).finrank_eq
      rw [← hfin, ((isFamilyT_iff K I).mp hIT).2.2.2]
    have hsq_ne : (squareSubmodule K I).map (Ideal.homToLinearMap I.subtype) ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank K ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype)) = 0 :=
        hbot ▸ finrank_bot K A
      rw [hsq_dim] at h0; omega
    obtain ⟨w, hw_sq, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsq_ne
    have hsq_span : (squareSubmodule K I).map (Ideal.homToLinearMap I.subtype) = K ∙ w :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_sq))
        (by rw [hsq_dim, finrank_span_singleton hw0])).symm
    have hw_ab : w * w = 0 := by
      rcases Submodule.mem_map.mp hw_sq with ⟨w', hw', hww'⟩
      have hmul0 : (w' * w' : I).1 = 0 := by
        have hmem : w' * w' ∈ derivedSeries K I 2 := by
          rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one]
          exact mul_mem_mulSubmodule hw' hw'
        rw [derivedSeries_two_eq_bot hIT, Submodule.mem_bot] at hmem
        exact congrArg Subtype.val hmem
      have hw'v : (w' : A) = w := hww'; simpa [hw'v] using hmul0
    have hsupp_I : submoduleSupport b I.toSubmodule = support b w := by
      rw [hsupp, hsq_span]; ext i; simp only [mem_submoduleSupport_iff]
      refine ⟨fun ⟨x, hx, hxi⟩ ↦ ?_,
        fun hwi ↦ ⟨w, Submodule.subset_span (Set.mem_singleton w), hwi⟩⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      exact support_smul_subset b c w hxi
    have hI_eq : I.toSubmodule = Submodule.span K (b '' (support b w : Set ι)) := by
      rw [isBasicIdeal_iff_eq_supportIdeal b hb I] at hIb
      rw [hIb, toSubmodule_supportIdeal, hsupp_I]
    have hwI : w ∈ I := (Submodule.mem_map.mp hw_sq).elim fun w' ⟨_, hww'⟩ ↦ hww' ▸ w'.2
    have hw_gen : IsStepGenerator b ⊥ w := isStepGenerator_bot (b := b) hb hw0 hw_ab fun x hx a ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      have hxa : (c • w) * a ∈ (squareSubmodule K I).map (Ideal.homToLinearMap I.subtype) := by
        rw [smul_mul_assoc]; refine Submodule.smul_mem _ c ?_
        rw [hb.mul_eq_sum_support]; refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
        have hiI : b i ∈ I := by
          rw [← Ideal.mem_toSubmodule, hI_eq]
          exact Submodule.subset_span ⟨i, (mem_span_image_iff_support_subset b _ w).mp
            (hI_eq ▸ hwI) hi, rfl⟩
        exact Submodule.mem_map.mpr ⟨⟨b i, hiI⟩ * ⟨b i, hiI⟩, mul_mem_squareSubmodule _ _, rfl⟩
      rwa [hsq_span] at hxa
    have hnil_le : mapBasicSubideal b hb hIb (nilradical K I) ≤ stepIdeal b ⊥ w hw_gen := by
      intro x hx; rw [mem_mapBasicSubideal_iff] at hx; rcases hx with ⟨y, hy, rfl⟩
      rw [mem_stepIdeal_iff b hb ⊥ w hw_gen]
      refine ⟨Submodule.mem_sup_left (hI_eq ▸ y.2), NonAssocAlgebra.Ideal.mem_bot.mpr ?_⟩
      rw [← Ideal.mem_toSubmodule, ← lem_annvsnilrad (K := K) (A := I) hIT] at hy
      rcases Submodule.mem_map.mp hw_sq with ⟨w', hw', hww'⟩
      have h1 := congrArg Subtype.val ((mem_annOfSquareSubmodule_iff.mp hy) w' hw').1
      have hw'v : (w' : A) = w := hww'; change (y : A) * (w' : A) = 0 at h1; rwa [hw'v] at h1
    exact le_trans hnil_le (by
      rw [supersolvableSeries_succ, supersolvableSeries_zero]
      exact stepIdeal_le_supersolvableStep b ⊥ w hw_gen)

end EqDefN1Repair

section Counterexamples

/-- **Remark L367 (`frattini_evolution.tex:367-369`)**: in `E = E_3(1, -1, 0)`, the sum of
`nil(E_{1,2})` (`E` itself) and `ann(E)` is not direct, as `e_2` (1-indexed `e_3`) lies in both.
-/
theorem ex_remark367_not_direct_sum (K : Type*) [Field K] :
    let ω := tkMatrix 3 (![(1 : K), -1, 0])
    let I12 : Ideal K (OfMatrix ω) := ⊤
    (nilradical K I12).toSubmodule.map (Ideal.homToLinearMap I12.subtype) ⊓
      (annihilatorIdeal K (OfMatrix ω)).toSubmodule ≠ ⊥ := by
  intro ω I12 hbot; let b := stdBasis ω
  have hsum : ∑ j : Fin 3, (![(1 : K), -1, 0] : Fin 3 → K) (Fin.castLE le_rfl j) = 0 := by
    simp [Fin.sum_univ_three]
  have hT_top : IsFamilyT K I12 := (isFamilyT_congr (topIdealEquivAux K (OfMatrix ω))).mpr
    (isFamilyT_ofMatrix_tkMatrix 3 (by omega) le_rfl _ hsum ⟨0, one_ne_zero⟩)
  have : FiniteDimensional K (OfMatrix ω) := Module.Finite.of_basis b
  have : FiniteDimensional K I12 :=
    Module.Finite.equiv (toLinearEquiv (topIdealEquivAux K (OfMatrix ω))).symm
  have he2_ann : b 2 ∈ annihilatorIdeal K (OfMatrix ω) := by
    rw [mem_annihilatorIdeal_iff]; intro y
    have h1 : b 2 * b 2 = 0 := by rw [stdBasis_mul_self_tkMatrix]; simp
    have h2 : y * b 2 = 0 := by
      rw [(isNaturalBasis_stdBasis ω).mul_basis_eq_smul_mul_self, h1, smul_zero]
    exact ⟨(isNaturalBasis_stdBasis ω).comm (b 2) y ▸ h2, h2⟩
  have he2_nil : (⟨b 2, Ideal.mem_top _⟩ : I12) ∈ nilradical K I12 := by
    rw [← Ideal.mem_toSubmodule, ← lem_annvsnilrad hT_top, mem_annOfSquareSubmodule_iff]
    intro y _; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change b 2 * (y : OfMatrix ω) = 0; exact ((mem_annihilatorIdeal_iff K _).mp he2_ann y.1).1
    · change (y : OfMatrix ω) * b 2 = 0; exact ((mem_annihilatorIdeal_iff K _).mp he2_ann y.1).2
  have hin : b 2 ∈ (nilradical K I12).toSubmodule.map (Ideal.homToLinearMap I12.subtype) ⊓
      (annihilatorIdeal K (OfMatrix ω)).toSubmodule :=
    ⟨Submodule.mem_map.mpr ⟨⟨b 2, Ideal.mem_top _⟩, he2_nil, rfl⟩, he2_ann⟩
  rw [hbot, Submodule.mem_bot] at hin; exact b.ne_zero 2 hin

private lemma e211_mul_self {K : Type*} [Field K] (i : Fin 3) :
    stdBasis (tkMatrix 2 (![(1 : K), -1, 1])) i * stdBasis (tkMatrix 2 (![(1 : K), -1, 1])) i =
      (![(1 : K), -1, 1] i) • (stdBasis (tkMatrix 2 (![(1 : K), -1, 1])) 0 +
        stdBasis (tkMatrix 2 (![(1 : K), -1, 1])) 1) := by
  rw [stdBasis_mul_self_tkMatrix]; congr 1; rw [Fin.sum_univ_three]; simp

private lemma e211_N1_eq_span (K : Type*) [Field K] :
    let ω := tkMatrix 2 (![(1 : K), -1, 1])
    let b := stdBasis ω
    (supersolvableSeries b 1).toSubmodule = K ∙ (b 0 + b 1) := by
  intro ω b; have hb := isNaturalBasis_stdBasis ω
  have hu_sq : (b 0 + b 1) * (b 0 + b 1) = 0 := by
    rw [hb.mul_self_add_of_disjoint_support (by rw [support_basis, support_basis]; simp),
      e211_mul_self 0, e211_mul_self 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
    funext j; simp [ofMatrix_add_apply, ofMatrix_neg_apply, ofMatrix_zero_apply]
  have hu0_ne : b 0 + b 1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : OfMatrix ω ↦ x 0) h
    simp only [ofMatrix_add_apply, ofMatrix_zero_apply, b, stdBasis_apply] at h0; norm_num at h0
  have hw_gen : IsStepGenerator b ⊥ (b 0 + b 1) :=
    isStepGenerator_bot (b := b) hb hu0_ne hu_sq fun x hx a ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [smul_mul_assoc, add_mul, hb.comm (b 0) a, hb.comm (b 1) a,
        hb.mul_basis_eq_smul_mul_self a 0, hb.mul_basis_eq_smul_mul_self a 1,
        e211_mul_self 0, e211_mul_self 1]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
    rw [supersolvableSeries_succ, supersolvableSeries_zero]
    exact stepIdeal_le_supersolvableStep b ⊥ _ hw_gen (mem_stepIdeal_self b hb ⊥ _ hw_gen))))
  rw [supersolvableSeries_succ, supersolvableSeries_zero, supersolvableStep_def, bot_sup_eq,
    Ideal.toSubmodule_sSup]
  refine iSup₂_le fun _ ⟨w, hw, hEq⟩ ↦ ?_; subst hEq
  intro x hx; change x ∈ stepIdeal b ⊥ w hw at hx; rw [mem_stepIdeal_iff b hb ⊥ w hw] at hx
  have hwx := hx.2; rw [NonAssocAlgebra.Ideal.mem_bot] at hwx
  have hw0 : w ≠ 0 := fun h ↦
    ((isStepGenerator_iff b ⊥ w).mp hw).1 (NonAssocAlgebra.Ideal.mem_bot.mpr h)
  obtain ⟨i₀, hi₀⟩ := (support_nonempty_iff (b := b)).mpr hw0
  obtain ⟨d₀, _, hm, hbm⟩ := isStepGenerator_mul_eq_smul_add_mod hw hb
    (Submodule.subset_span ⟨i₀, hi₀, rfl⟩) (b i₀)
  rw [NonAssocAlgebra.Ideal.mem_bot] at hm
  have hd₀ : b i₀ * b i₀ = d₀ • w := by rw [hbm, hm, add_zero]
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, e211_mul_self i₀] at hd₀
    have h0c := congrArg (fun z : OfMatrix ω ↦ z 0) hd₀
    fin_cases i₀ <;> simp only [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_zero_apply,
      stdBasis_apply] at h0c <;> norm_num at h0c
  let cw : K := d₀⁻¹ * ![(1 : K), -1, 1] i₀
  have hw_eq : w = cw • (b 0 + b 1) := by
    rw [← inv_smul_smul₀ hd₀_ne w, ← hd₀, e211_mul_self i₀, smul_smul]
  have hcw0 : cw ≠ 0 := fun h0 ↦ hw0 (by rw [hw_eq, h0, zero_smul])
  have hx_span : x ∈ Submodule.span K (b '' ({0, 1} : Set (Fin 3))) := by
    have hsupp_w : support b w = {0, 1} := by
      rw [hw_eq, support_smul b hcw0]; ext i; fin_cases i <;> simp [b, mem_support_iff]
    simpa [Ideal.toSubmodule_bot, sup_bot_eq, hsupp_w] using hx.1
  have hx2 : x 2 = 0 := by
    by_contra hnz
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
      (mem_span_image_iff_support_subset b _ x).mp hx_span (mem_support_iff.mpr hnz)
    simp at h2
  have hx01 : x 0 = x 1 := by
    have hmul0 := congrArg (fun z : OfMatrix ω ↦ z 0) hwx
    rw [ofMatrix_mul_apply, Fin.sum_univ_three, hw_eq] at hmul0
    have hω00 : ω 0 0 = 1 := by simp [ω, tkMatrix_apply]
    have hω10 : ω 1 0 = -1 := by simp [ω, tkMatrix_apply]
    simp only [hω00, hω10, ofMatrix_zero_apply, ofMatrix_smul_apply, ofMatrix_add_apply, b,
      stdBasis_apply, hx2] at hmul0
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add,
      mul_one] at hmul0
    have hmul0' : cw * (x 0 - x 1) = 0 := by linear_combination hmul0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0').resolve_left hcw0)
  exact Submodule.mem_span_singleton.mpr ⟨x 0, by
    funext j; fin_cases j <;>
      simp [b, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply, hx01, hx2]⟩

/-- **Remark L370 (`frattini_evolution.tex:370-373`)**: in `E = E_2(1, -1, 1)` over any field `K`,
the `Γ`-part `∑_{j ∈ Γ_2} \overline{I_{2,j}}` does not equal `ann(E / N^1(E))`: `\overline{e_1}`
lies in `ann(E / N^1(E))` while `1 ∈ supp(N^1(E))`. -/
theorem ex_remark370_quotient_ann_ne (K : Type*) [Field K] :
    let ω := tkMatrix 2 (![(1 : K), -1, 1])
    let b := stdBasis ω
    let N1 := supersolvableSeries b 1
    (⨆ (w : OfMatrix ω) (hw : IsStepGenerator b N1 w)
        (_hann : N1.mkQ w ∈ annihilator K (OfMatrix ω ⧸ N1)),
        stepQuotientIdeal b N1 w hw) ≠ annihilatorIdeal K (OfMatrix ω ⧸ N1) := by
  intro ω b N1 heq; have hN1 : N1.toSubmodule = K ∙ (b 0 + b 1) := e211_N1_eq_span K
  have he0_ann : N1.mkQ (b 0) ∈ annihilatorIdeal K (OfMatrix ω ⧸ N1) := by
    rw [mem_annihilatorIdeal_iff]; intro y; obtain ⟨u, rfl⟩ := N1.mkQ_surjective y
    have h1 : N1.mkQ (b 0) * N1.mkQ u = 0 := by
      rw [← map_mul N1.mkQ, Ideal.mkQ_eq_zero_iff, (isNaturalBasis_stdBasis ω).comm,
        (isNaturalBasis_stdBasis ω).mul_basis_eq_smul_mul_self, e211_mul_self 0,
        ← Ideal.mem_toSubmodule, hN1]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    exact ⟨h1, by rw [← map_mul N1.mkQ, (isNaturalBasis_stdBasis ω).comm, map_mul, h1]⟩
  rw [← heq] at he0_ann
  have hle : (⨆ (w : OfMatrix ω) (hw : IsStepGenerator b N1 w)
      (_hann : N1.mkQ w ∈ annihilator K (OfMatrix ω ⧸ N1)),
      stepQuotientIdeal b N1 w hw).toSubmodule ≤ K ∙ N1.mkQ (b 2) := by
    rw [Ideal.toSubmodule_iSup]; refine iSup_le fun w ↦ ?_
    rw [Ideal.toSubmodule_iSup]; refine iSup_le fun hw ↦ ?_
    rw [Ideal.toSubmodule_iSup]; refine iSup_le fun hann ↦ ?_
    rw [(stepIdeal_quotient_eq_span_of_mem_ann b (isNaturalBasis_stdBasis ω) N1 w hw hann).1]
    refine iSup₂_le fun k hk ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
    have hk2 : k = 2 := by
      have h01 : b 0 + b 1 ∈ N1 := by
        rw [← Ideal.mem_toSubmodule, hN1]; exact Submodule.subset_span (Set.mem_singleton _)
      have hdisj := ((isStepGenerator_iff b N1 w).mp hw).2.2.1 k hk (b 0 + b 1) h01
      rw [mem_support_iff, map_add, Finsupp.add_apply, Module.Basis.repr_self,
        Module.Basis.repr_self] at hdisj
      fin_cases k <;> [simp at hdisj; simp at hdisj; rfl]
    subst hk2; exact Submodule.subset_span (Set.mem_singleton _)
  rcases Submodule.mem_span_singleton.mp (hle he0_ann) with ⟨c, hc⟩
  have hmemN1 : b 0 - c • b 2 ∈ N1 := by
    rw [← Ideal.mkQ_eq_zero_iff, map_sub, map_smul, hc, sub_self]
  rw [← Ideal.mem_toSubmodule, hN1, Submodule.mem_span_singleton] at hmemN1
  rcases hmemN1 with ⟨t, ht⟩
  have h0 := congrArg (fun x : OfMatrix ω ↦ x 0) ht
  have h1 := congrArg (fun x : OfMatrix ω ↦ x 1) ht
  simp only [ofMatrix_sub_apply, ofMatrix_smul_apply, ofMatrix_add_apply, b,
    stdBasis_apply] at h0 h1
  norm_num at h0 h1; exact one_ne_zero (h0.symm.trans h1)

/-- **Case 1 Disproof of Eq. (3.1) (`eq:def_n1`, `frattini_evolution.tex:352`)**: on `E_2(1, -1, 1)`
over any field `K`, `N^1(E)` has dimension `1` (`span{e_0 + e_1}`), whereas the un-repaired RHS of
Eq. (3.1) has dimension `2` (`span{e_0 + e_1, e_2}`), so they are not equal. -/
theorem eq_def_n1_rhs_ne_lhs_counterexample (K : Type*) [Field K] :
    let ω := tkMatrix 2 (![(1 : K), -1, 1])
    let b := stdBasis ω
    Module.finrank K (supersolvableSeries b 1).toSubmodule = 1 ∧
    Module.finrank K
      (((⨆ (I : Ideal K (OfMatrix ω)) (hI : IsBasicIdeal b I ∧ IsFamilyT K I),
          mapBasicSubideal b (isNaturalBasis_stdBasis ω) hI.1 (nilradical K I)) ⊔
        annihilatorIdeal K (OfMatrix ω)).toSubmodule) = 2 ∧
    supersolvableSeries b 1 ≠
      (⨆ (I : Ideal K (OfMatrix ω)) (hI : IsBasicIdeal b I ∧ IsFamilyT K I),
        mapBasicSubideal b (isNaturalBasis_stdBasis ω) hI.1 (nilradical K I)) ⊔
      annihilatorIdeal K (OfMatrix ω) := by
  intro ω b
  have hN1 : (supersolvableSeries b 1).toSubmodule = K ∙ (b 0 + b 1) := e211_N1_eq_span K
  have hu_ne : b 0 + b 1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : OfMatrix ω ↦ x 0) h
    simp only [ofMatrix_add_apply, ofMatrix_zero_apply, b, stdBasis_apply] at h0; norm_num at h0
  have hdim1 : Module.finrank K (supersolvableSeries b 1).toSubmodule = 1 := by
    rw [hN1, finrank_span_singleton hu_ne]
  have hsum : ∑ j : Fin 2, (![(1 : K), -1, 1] : Fin 3 → K) (Fin.castLE (by omega) j) = 0 := by
    simp [Fin.sum_univ_two]
  have hpos : ∀ j : Fin 2, (![(1 : K), -1, 1] : Fin 3 → K) (Fin.castLE (by omega) j) ≠ 0 := by
    intro j; fin_cases j <;> simp
  have hres := th_nilrad_dim1_ofMatrix 2 le_rfl (by omega) ![(1 : K), -1, 1] hsum hpos
  have hT_top : IsFamilyT K (⊤ : Ideal K (OfMatrix ω)) :=
    (isFamilyT_congr (topIdealEquivAux K (OfMatrix ω))).mpr
      (isFamilyT_ofMatrix_tkMatrix 2 (by omega) (by omega) ![(1 : K), -1, 1] hsum ⟨0, one_ne_zero⟩)
  have htop_basic : IsBasicIdeal b (⊤ : Ideal K (OfMatrix ω)) :=
    (isBasicIdeal_iff_eq_span_image b (isNaturalBasis_stdBasis ω) ⊤).mpr
      ⟨Set.univ, by rw [Ideal.toSubmodule_top, Set.image_univ, b.span_eq]⟩
  have hrhs_eq : ((⨆ (I : Ideal K (OfMatrix ω)) (hI : IsBasicIdeal b I ∧ IsFamilyT K I),
      mapBasicSubideal b (isNaturalBasis_stdBasis ω) hI.1 (nilradical K I)) ⊔
      annihilatorIdeal K (OfMatrix ω)).toSubmodule =
      Submodule.span K ({b 0 + b 1, b 2} : Set (OfMatrix ω)) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.toSubmodule_sup, Ideal.toSubmodule_iSup]; refine sup_le (iSup_le fun I ↦ ?_) ?_
      · rw [Ideal.toSubmodule_iSup]; refine iSup_le fun ⟨_, hIT⟩ ↦ ?_
        have : FiniteDimensional K (OfMatrix ω) := Module.Finite.of_basis b
        have : FiniteDimensional K I := inferInstanceAs (FiniteDimensional K I.toSubmodule)
        rw [toSubmodule_mapBasicSubideal, ← lem_annvsnilrad (K := K) (A := I) hIT,
          Submodule.map_le_iff_le_comap]
        intro x hx; change (x : OfMatrix ω) ∈ Submodule.span K {b 0 + b 1, b 2}
        have hsq_dim :
            Module.finrank K ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype)) = 1 := by
          have hfin := (Submodule.equivMapOfInjective (Ideal.homToLinearMap I.subtype)
            I.subtype_injective (squareSubmodule K I)).finrank_eq
          rw [← hfin, ((isFamilyT_iff K I).mp hIT).2.2.2]
        have hsq_ne : (squareSubmodule K I).map (Ideal.homToLinearMap I.subtype) ≠ ⊥ := by
          intro hbot
          have h0 :
              Module.finrank K ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype)) = 0 :=
            hbot ▸ finrank_bot K (OfMatrix ω)
          rw [hsq_dim] at h0; omega
        obtain ⟨w, hw_sq, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsq_ne
        rcases Submodule.mem_map.mp hw_sq with ⟨w', hw', hww'⟩
        have hmem_sp : w ∈ Submodule.span K ({b 0 + b 1} : Set (OfMatrix ω)) := by
          have hsub : squareSubmodule K I ≤
              (Submodule.span K ({b 0 + b 1} : Set (OfMatrix ω))).comap
                (Ideal.homToLinearMap I.subtype) := by
            rw [squareSubmodule_def, mulSubmodule_le_iff]; intro u _ v _
            change u.1 * v.1 ∈ Submodule.span K ({b 0 + b 1} : Set (OfMatrix ω))
            rw [(isNaturalBasis_stdBasis ω).mul_eq_sum_support]
            refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
            rw [e211_mul_self j]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          exact hww' ▸ hsub hw'
        rcases Submodule.mem_span_singleton.mp hmem_sp with ⟨cw, hcw⟩
        have hcw0 : cw ≠ 0 := fun h0 ↦ hw0 (by rw [← hcw, h0, zero_smul])
        have hmul0 := congrArg (fun z : OfMatrix ω ↦ z 0)
          (congrArg Subtype.val ((mem_annOfSquareSubmodule_iff.mp hx) w' hw').1)
        have hw'val : w'.1 = cw • (b 0 + b 1) := by
          change (Ideal.homToLinearMap I.subtype) w' = _; rw [hww', ← hcw]
        change (x.1 * w'.1) 0 = 0 at hmul0
        rw [ofMatrix_mul_apply, Fin.sum_univ_three, hw'val] at hmul0
        have hω00 : ω 0 0 = 1 := by simp [ω, tkMatrix_apply]
        have hω10 : ω 1 0 = -1 := by simp [ω, tkMatrix_apply]
        simp only [hω00, hω10, ofMatrix_smul_apply, ofMatrix_add_apply, b, stdBasis_apply] at hmul0
        simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add,
          mul_one] at hmul0
        have hmul0' : cw * (x.1 0 - x.1 1) = 0 := by linear_combination hmul0
        have hx01 : x.1 0 = x.1 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul0').resolve_left hcw0)
        have hx_eq : x.1 = x.1 0 • (b 0 + b 1) + x.1 2 • b 2 := by
          funext j; fin_cases j <;>
            simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply, hx01]
        rw [hx_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      · rw [toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K _ b
          (isNaturalBasis_stdBasis ω), Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩; rw [Set.mem_ofPred_eq, e211_mul_self i] at hi; exfalso
        have h0 := congrArg (fun z : OfMatrix ω ↦ z 0) hi
        fin_cases i <;> simp only [ofMatrix_smul_apply, ofMatrix_add_apply, ofMatrix_zero_apply,
          stdBasis_apply] at h0 <;> norm_num at h0
    · have : FiniteDimensional K (OfMatrix ω) := Module.Finite.of_basis b
      have hnil_top : (nilradical K (⊤ : Ideal K (OfMatrix ω))).toSubmodule.map
          (Ideal.homToLinearMap (⊤ : Ideal K (OfMatrix ω)).subtype) =
          tkNilradicalSubmodule 2 (by omega) ![(1 : K), -1, 1] := by
        have hmap := nilradical_map (topIdealEquivAux K (OfMatrix ω))
          ((hasUniqueMaximalNilpotentIdeal_congr (topIdealEquivAux K (OfMatrix ω))).mpr hres.1)
        have hsub : (nilradical K (⊤ : Ideal K (OfMatrix ω))).toSubmodule.map
            (Ideal.homToLinearMap (⊤ : Ideal K (OfMatrix ω)).subtype) =
            (nilradical K (OfMatrix ω)).toSubmodule := by
          rw [← hmap]; ext y; simp [topIdealEquivAux]
        exact hsub.trans hres.2.1
      have hsup_top : (mapBasicSubideal b (isNaturalBasis_stdBasis ω) htop_basic
            (nilradical K (⊤ : Ideal K (OfMatrix ω)))).toSubmodule ≤
          (⨆ (I : Ideal K (OfMatrix ω)) (hI : IsBasicIdeal b I ∧ IsFamilyT K I),
            mapBasicSubideal b (isNaturalBasis_stdBasis ω) hI.1 (nilradical K I)).toSubmodule := by
        rw [Ideal.toSubmodule_iSup]; refine le_iSup_of_le (⊤ : Ideal K (OfMatrix ω)) ?_
        rw [Ideal.toSubmodule_iSup]; exact le_iSup_of_le ⟨htop_basic, hT_top⟩ le_rfl
      refine Submodule.span_le.mpr ?_; rintro _ (rfl | rfl)
      · have h01 : b 0 + b 1 ∈ mapBasicSubideal b (isNaturalBasis_stdBasis ω) htop_basic
            (nilradical K (⊤ : Ideal K (OfMatrix ω))) := by
          rw [← Ideal.mem_toSubmodule, toSubmodule_mapBasicSubideal, hnil_top,
            mem_tkNilradicalSubmodule_iff, Fin.sum_univ_two]
          change ![(1 : K), -1, 1] 0 * (b 0 + b 1) 0 + ![(1 : K), -1, 1] 1 * (b 0 + b 1) 1 = 0
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ofMatrix_add_apply, b,
            stdBasis_apply]; norm_num
        rw [Ideal.toSubmodule_sup]; exact Submodule.mem_sup_left (hsup_top h01)
      · have hb2 : b 2 ∈ mapBasicSubideal b (isNaturalBasis_stdBasis ω) htop_basic
            (nilradical K (⊤ : Ideal K (OfMatrix ω))) := by
          rw [← Ideal.mem_toSubmodule, toSubmodule_mapBasicSubideal, hnil_top,
            mem_tkNilradicalSubmodule_iff, Fin.sum_univ_two]
          change ![(1 : K), -1, 1] 0 * (b 2) 0 + ![(1 : K), -1, 1] 1 * (b 2) 1 = 0
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, b, stdBasis_apply]; norm_num
        rw [Ideal.toSubmodule_sup]; exact Submodule.mem_sup_left (hsup_top hb2)
  have hli : LinearIndependent K ![b 0 + b 1, b 2] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (fun x : OfMatrix ω ↦ x 0) hc
    have h2 := congrArg (fun x : OfMatrix ω ↦ x 2) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ofMatrix_add_apply,
      ofMatrix_smul_apply, ofMatrix_zero_apply, b, stdBasis_apply] at h0 h2
    norm_num at h0 h2; fin_cases i <;> assumption
  have hdim2 : Module.finrank K
      (((⨆ (I : Ideal K (OfMatrix ω)) (hI : IsBasicIdeal b I ∧ IsFamilyT K I),
          mapBasicSubideal b (isNaturalBasis_stdBasis ω) hI.1 (nilradical K I)) ⊔
        annihilatorIdeal K (OfMatrix ω)).toSubmodule) = 2 := by
    rw [hrhs_eq, show ({b 0 + b 1, b 2} : Set (OfMatrix ω)) = Set.range ![b 0 + b 1, b 2] by
      ext x; simp [or_comm], finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hdim1, hdim2, fun heq ↦ by
    have := congrArg (fun I : Ideal K (OfMatrix ω) ↦ Module.finrank K I.toSubmodule) heq
    rw [hdim1, hdim2] at this; omega⟩

end Counterexamples

end RemarksAndCase1EqDefN1

end Papers.arxiv_2507_01935
