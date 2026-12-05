module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14359.Curves

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Generic Linear Projections Preserving Line and Conic Conditions

This module constructs generic surjective linear projections $\mathbb{K}^{d+1} \to \mathbb{K}^d$
over any characteristic-zero field, used in Hakopian and Khachatryan (*On the extension of a class
of Hermite multivariate interpolation problems*, `arXiv:2509.14359`) for dimensional lifting from
dimension $2$ (for `d ≥ 2` preserving non-collinearity) and from dimension $3$ (for `d ≥ 3`
preserving non-collinearity and non-coplanarity).

## Main declarations

* `Papers.arxiv_2509_14359.projDir`: linear projection
  `z ↦ (i ↦ z i.castSucc - z (Fin.last d) * w i)` along direction `Fin.snoc w 1`, together with
  `projDir_surjective` and `projDir_snoc_one`.
* `Papers.arxiv_2509_14359.exists_generic_proj_collinear`: for `2 ≤ d`, existence of
  `w : Fin d → K` for which `projDir w` preserves injectivity of `x` and non-collinearity of
  every subset.
* `Papers.arxiv_2509_14359.exists_generic_proj_coplanar`: for `3 ≤ d`, existence of
  `w : Fin d → K` for which `projDir w` preserves injectivity of `x`, non-collinearity, and
  non-coplanarity.
* `Papers.arxiv_2509_14359.satisfiesLineCond_projDir`,
  `Papers.arxiv_2509_14359.satisfiesConicCond_projDir`: transfer of `SatisfiesLineCond` and
  `SatisfiesConicCond` under generic `projDir w`.

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\label{th:2n+1}` (higher-dimensional lifting) —
    `Papers.arxiv_2509_14359.exists_generic_proj_collinear`,
    `Papers.arxiv_2509_14359.satisfiesLineCond_projDir`
  * `\label{th:2n+2}` Step 5 (repaired `k ≥ 4 → k = 3` generic projection) —
    `Papers.arxiv_2509_14359.exists_generic_proj_coplanar`,
    `Papers.arxiv_2509_14359.satisfiesConicCond_projDir`

## Formalization notes

None in this module; the `k = 3` obstruction that prevents generic projection directly down to
`k = 2` is documented in `StepFiveProjection.lean` and `Papers/arxiv_2509_14359/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial

section GenericProjections

/-- Linear projection from `Fin (d + 1) → K` to `Fin d → K` along direction `Fin.snoc w 1`. -/
def projDir {d : ℕ} {K : Type*} [Ring K] (w : Fin d → K) :
    (Fin (d + 1) → K) →ₗ[K] (Fin d → K) where
  toFun z i := z i.castSucc - z (Fin.last d) * w i
  map_add' a b := by
    ext i; simp only [Pi.add_apply, add_mul]; abel
  map_smul' c a := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_assoc]

@[simp]
theorem projDir_apply {d : ℕ} {K : Type*} [Ring K] (w : Fin d → K) (z : Fin (d + 1) → K)
    (i : Fin d) :
    projDir w z i = z i.castSucc - z (Fin.last d) * w i := rfl

@[simp]
theorem projDir_snoc_zero {d : ℕ} {K : Type*} [Ring K] (w u : Fin d → K) :
    projDir w (Fin.snoc u 0) = u := by
  ext i
  simp

theorem projDir_surjective {d : ℕ} {K : Type*} [Ring K] (w : Fin d → K) :
    Function.Surjective (projDir w) :=
  fun u ↦ ⟨Fin.snoc u 0, projDir_snoc_zero w u⟩

@[simp]
theorem projDir_snoc_one {d : ℕ} {K : Type*} [Ring K] (w : Fin d → K) :
    projDir w (Fin.snoc w 1) = 0 := by
  ext i
  simp

private lemma mem_ker_projDir_iff {d : ℕ} {K : Type*} [Field K] (w : Fin d → K)
    (z : Fin (d + 1) → K) :
    projDir w z = 0 ↔ ∃ c : K, z = c • Fin.snoc w 1 := by
  constructor
  · intro hz
    refine ⟨z (Fin.last d), ?_⟩
    ext r
    cases r using Fin.lastCases with
    | last => simp
    | cast i =>
      have hi := congrFun hz i
      simp only [projDir_apply, Pi.zero_apply, sub_eq_zero] at hi
      simp [hi]
  · rintro ⟨c, rfl⟩
    simp

private lemma exists_nonzero_linear_of_finrank_le {d : ℕ} {K : Type*} [Field K]
    (W : Submodule K (Fin (d + 1) → K)) (hW : Module.finrank K W ≤ d) :
    ∃ f : (Fin (d + 1) → K) →ₗ[K] K, f ≠ 0 ∧ W ≤ LinearMap.ker f := by
  have hW_ne : W ≠ ⊤ := fun h ↦ by
    have := h ▸ hW
    simp at this
  obtain ⟨v, hv⟩ := SetLike.exists_notMem_of_ne_top W hW_ne
  have hmk : W.mkQ v ≠ 0 := fun h ↦ hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  let b := Module.Free.chooseBasis K ((Fin (d + 1) → K) ⧸ W)
  have hex : ∃ idx, b.repr (W.mkQ v) idx ≠ 0 := by
    by_contra hall; push Not at hall
    exact hmk (b.repr.injective (Finsupp.ext fun idx ↦ by simpa using hall idx))
  obtain ⟨idx, hidx⟩ := hex
  let f : (Fin (d + 1) → K) →ₗ[K] K := (b.coord idx).comp W.mkQ
  have hle : W ≤ LinearMap.ker f := fun w hw ↦ by
    change b.repr (W.mkQ w) idx = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero,
      Finsupp.zero_apply]
  have hf_ne : f ≠ 0 := fun h0 ↦ hidx (by simpa [f] using LinearMap.congr_fun h0 v)
  exact ⟨f, hf_ne, hle⟩

private noncomputable def linEvalSnoc {d : ℕ} {K : Type*} [CommSemiring K]
    (f : (Fin (d + 1) → K) →ₗ[K] K) : MvPolynomial (Fin d) K :=
  C (f (Pi.single (Fin.last d) 1)) + ∑ i : Fin d, C (f (Pi.single i.castSucc 1)) * X i

private lemma eval_linEvalSnoc {d : ℕ} {K : Type*} [CommRing K]
    (f : (Fin (d + 1) → K) →ₗ[K] K) (w : Fin d → K) :
    eval w (linEvalSnoc f) = f (Fin.snoc w 1) := by
  have hsnoc : Fin.snoc w (1 : K) =
      Pi.single (Fin.last d) 1 + ∑ i : Fin d, w i • Pi.single i.castSucc 1 := by
    ext r
    cases r using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Pi.add_apply, Pi.single_eq_same, Finset.sum_apply]
      have h0 : ∑ i : Fin d, (w i • Pi.single (M := fun _ ↦ K) i.castSucc 1) (Fin.last d) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [Fin.castSucc_ne_last i]
      rw [h0, add_zero]
    | cast j =>
      rw [Fin.snoc_castSucc, Pi.add_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), zero_add,
        Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Fin.castSucc_inj.ne.mpr hij]
      · intro h; exact absurd (Finset.mem_univ j) h
  rw [linEvalSnoc, map_add, eval_C, map_sum, hsnoc, map_add]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma linEvalSnoc_ne_zero {d : ℕ} {K : Type*} [Field K]
    {f : (Fin (d + 1) → K) →ₗ[K] K} (hf : f ≠ 0) :
    linEvalSnoc f ≠ 0 := by
  intro h0
  apply hf
  apply LinearMap.ext
  intro z
  have hz : z = z (Fin.last d) • Pi.single (Fin.last d) 1 +
      ∑ i : Fin d, z i.castSucc • Pi.single i.castSucc 1 := by
    ext r
    cases r using Fin.lastCases with
    | last =>
      rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Finset.sum_apply]
      have hz0 : ∑ i : Fin d, (z i.castSucc • Pi.single (M := fun _ ↦ K) i.castSucc 1)
          (Fin.last d) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [Fin.castSucc_ne_last i]
      rw [hz0, add_zero]
    | cast j =>
      rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), smul_eq_mul,
        mul_zero, zero_add, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Fin.castSucc_inj.ne.mpr hij]
      · intro h; exact absurd (Finset.mem_univ j) h
  have hc_last : f (Pi.single (Fin.last d) 1) = 0 := by
    have hcf := congrArg (fun p : MvPolynomial (Fin d) K ↦ p.coeff 0) h0
    have hne (i : Fin d) : (0 : Fin d →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simpa [linEvalSnoc, ← smul_eq_C_mul, hne] using hcf
  have hc_cast (i : Fin d) : f (Pi.single i.castSucc 1) = 0 := by
    have hcf := congrArg (fun p : MvPolynomial (Fin d) K ↦ p.coeff (Finsupp.single i 1)) h0
    have hne0 : Finsupp.single i 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hsum : (∑ u : Fin d, (C (f (Pi.single u.castSucc 1)) * X u).coeff (Finsupp.single i 1)) =
        f (Pi.single i.castSucc 1) := by
      rw [Finset.sum_eq_single i]
      · simp only [← smul_eq_C_mul, coeff_smul, coeff_X, ↓reduceIte, smul_eq_mul, mul_one]
      · intro u _ hui
        rw [← smul_eq_C_mul, coeff_smul, coeff_X]
        have hne : Finsupp.single u 1 ≠ Finsupp.single i 1 := by
          intro h; exact hui ((Finsupp.single_left_inj one_ne_zero).mp h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    simpa [linEvalSnoc, map_add, coeff_C, hne0.symm, coeff_sum, hsum] using hcf
  conv_lhs => rw [hz]
  simp [map_add, map_sum, map_smul, hc_last, hc_cast]

private lemma exists_snoc_one_notMem_submodules {d : ℕ} {ι K : Type*} [Finite ι] [Field K]
    [CharZero K] (Ws : ι → Submodule K (Fin (d + 1) → K))
    (hWs : ∀ a, Module.finrank K (Ws a) ≤ d) :
    ∃ w : Fin d → K, ∀ a, Fin.snoc w 1 ∉ Ws a := by
  classical
  have := Fintype.ofFinite ι
  have hf_ex : ∀ a, ∃ f : (Fin (d + 1) → K) →ₗ[K] K, f ≠ 0 ∧ Ws a ≤ LinearMap.ker f :=
    fun a ↦ exists_nonzero_linear_of_finrank_le (Ws a) (hWs a)
  choose f hf_ne hf_ker using hf_ex
  let G : MvPolynomial (Fin d) K := ∏ a : ι, linEvalSnoc (f a)
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ linEvalSnoc_ne_zero (hf_ne a)
  have hfun : ¬ ∀ w : Fin d → K, eval w G = 0 := fun h ↦ hG (MvPolynomial.funext h)
  push Not at hfun
  obtain ⟨w, hw⟩ := hfun
  refine ⟨w, fun a hmem ↦ ?_⟩
  have hev : eval w (linEvalSnoc (f a)) = 0 := by
    rw [eval_linEvalSnoc]
    exact LinearMap.mem_ker.mp (hf_ker a hmem)
  apply hw
  dsimp only [G]
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) hev

private lemma exists_triple_not_collinear_of_not_collinear {m : ℕ} {K : Type*} [Field K]
    {S : Set (Fin m → K)} (hnc : ¬ Collinear K S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ¬ Collinear K ({a, b, c} : Set (Fin m → K)) := by
  by_contra hall
  push Not at hall
  apply hnc
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact collinear_empty K (Fin m → K)
  · by_cases hsingle : ∀ p ∈ S, p = p₀
    · have hsub : S ⊆ ({p₀} : Set (Fin m → K)) := fun p hp ↦
        Set.mem_singleton_iff.mpr (hsingle p hp)
      exact (collinear_singleton K p₀).subset hsub
    · push Not at hsingle
      obtain ⟨p₁, hp₁, hp₁₀⟩ := hsingle
      have hsub : S ⊆ (line[K, p₀, p₁] : Set (Fin m → K)) := fun p hp ↦
        (hall p₀ hp₀ p₁ hp₁ p hp).mem_affineSpan_of_mem_of_ne
          (Set.mem_insert p₀ _) (Set.mem_insert_of_mem _ (Set.mem_insert p₁ _))
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton p))) hp₁₀.symm
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p₀, p₁ -ᵥ p₀, fun p hp ↦ ?_⟩
      have hp' : p -ᵥ p₀ ∈ (line[K, p₀, p₁]).direction :=
        AffineSubspace.vsub_mem_direction (hsub hp) (left_mem_affineSpan_pair K p₀ p₁)
      rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hp'
      obtain ⟨r, hr⟩ := hp'
      refine ⟨-r, ?_⟩
      rw [vadd_eq_add, vsub_eq_sub, neg_smul, ← smul_neg, neg_sub, ← vsub_eq_sub p₀ p₁, hr,
        vsub_eq_sub, sub_add_cancel]

private lemma exists_quad_not_coplanar_of_not_coplanar {m : ℕ} {K : Type*} [Field K]
    {S : Set (Fin m → K)} (hnc : ¬ Coplanar K S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ e ∈ S,
      ¬ Collinear K ({a, b, c} : Set (Fin m → K)) ∧
        e ∉ affineSpan K ({a, b, c} : Set (Fin m → K)) := by
  have hnot_col : ¬ Collinear K S := fun hc ↦ hnc hc.coplanar
  obtain ⟨a, ha, b, hb, c, hc, habc⟩ := exists_triple_not_collinear_of_not_collinear hnot_col
  by_contra hall
  push Not at hall
  apply hnc
  have hsub : S ⊆ (affineSpan K ({a, b, c} : Set (Fin m → K)) : Set (Fin m → K)) := fun e he ↦
    hall a ha b hb c hc e he habc
  rw [Coplanar]
  have hdir : vectorSpan K S ≤ vectorSpan K ({a, b, c} : Set (Fin m → K)) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    have hmem := AffineSubspace.vsub_mem_direction (hsub hp) (hsub hq)
    rwa [direction_affineSpan] at hmem
  exact (Submodule.rank_mono hdir).trans (coplanar_triple K a b c)

private lemma linearIndependent_vsub_two {m : ℕ} {K : Type*} [Field K]
    {a b c : Fin m → K} (habc : ¬ Collinear K ({a, b, c} : Set (Fin m → K))) :
    LinearIndependent K ![b - a, c - a] := by
  have hind := affineIndependent_iff_not_collinear_set.mpr habc
  rw [affineIndependent_iff_linearIndependent_vsub K _ (0 : Fin 3)] at hind
  let idx : Fin 2 → {x : Fin 3 // x ≠ 0} := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
  have hidx : Function.Injective idx := fun i j h ↦
    Fin.succ_inj.mp (congrArg Subtype.val h)
  convert hind.comp idx hidx using 1
  ext i j
  fin_cases i <;> rfl

private lemma linearIndependent_vsub_three {m : ℕ} {K : Type*} [Field K]
    {a b c e : Fin m → K} (habc : ¬ Collinear K ({a, b, c} : Set (Fin m → K)))
    (he : e ∉ affineSpan K ({a, b, c} : Set (Fin m → K))) :
    LinearIndependent K ![b - a, c - a, e - a] := by
  have hlin2 := linearIndependent_vsub_two habc
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg2 : g 2 = 0 := by
    by_contra hg20
    apply he
    have he_sub : e - a = (-(g 2)⁻¹ * g 0) • (b - a) + (-(g 2)⁻¹ * g 1) • (c - a) := by
      have hg' : g 0 • (b - a) + g 1 • (c - a) + g 2 • (e - a) = 0 := by
        simpa [Fin.sum_univ_three] using hg
      have hsc := congrArg ((g 2)⁻¹ • ·) hg'
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hg20, one_smul,
        smul_zero] at hsc
      rw [eq_neg_of_add_eq_zero_right hsc, neg_add, ← neg_smul, ← neg_smul]
      congr 2 <;> ring
    have hba : b - a ∈ (affineSpan K ({a, b, c} : Set (Fin m → K))).direction := by
      rw [direction_affineSpan]; exact vsub_mem_vectorSpan K (by simp) (by simp)
    have hca : c - a ∈ (affineSpan K ({a, b, c} : Set (Fin m → K))).direction := by
      rw [direction_affineSpan]; exact vsub_mem_vectorSpan K (by simp) (by simp)
    have hdir : e - a ∈ (affineSpan K ({a, b, c} : Set (Fin m → K))).direction := by
      rw [he_sub]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hba) (Submodule.smul_mem _ _ hca)
    have ha_mem : a ∈ affineSpan K ({a, b, c} : Set (Fin m → K)) := subset_affineSpan K _ (by simp)
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdir ha_mem
  have h01 : (∑ i : Fin 2, g i.castSucc • ![b - a, c - a] i) = 0 := by
    have hg' : g 0 • (b - a) + g 1 • (c - a) + g 2 • (e - a) = 0 := by
      simpa [Fin.sum_univ_three] using hg
    simpa [Fin.sum_univ_two, hg2] using hg'
  have h2 := (Fintype.linearIndependent_iff.mp hlin2) (fun i ↦ g i.castSucc) h01
  intro i
  fin_cases i
  · exact h2 0
  · exact h2 1
  · exact hg2

private lemma ker_disjoint_preserve_collinear {d : ℕ} {K : Type*} [Field K] (w : Fin d → K)
    {a b c : Fin (d + 1) → K} (habc : ¬ Collinear K ({a, b, c} : Set (Fin (d + 1) → K)))
    (hw : Fin.snoc w 1 ∉ Submodule.span K ({b - a, c - a} : Set (Fin (d + 1) → K))) :
    ¬ Collinear K ({projDir w a, projDir w b, projDir w c} : Set (Fin d → K)) := by
  intro hcol
  have hlin_ind : LinearIndependent K ![b - a, c - a] := linearIndependent_vsub_two habc
  have hdep := collinear_iff_not_affineIndependent_set.mp hcol
  rw [affineIndependent_iff_linearIndependent_vsub K _ (0 : Fin 3)] at hdep
  let idx : Fin 2 → {x : Fin 3 // x ≠ 0} := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
  have hidx : Function.Injective idx := fun i j h ↦ Fin.succ_inj.mp (congrArg Subtype.val h)
  have hlin_dep :
      ¬ LinearIndependent K ![projDir w b - projDir w a, projDir w c - projDir w a] := by
    intro hli
    apply hdep
    have hli' : LinearIndependent K
        (fun p : {x : Fin 3 // x ≠ 0} ↦
          ![projDir w a, projDir w b, projDir w c] p -ᵥ
            ![projDir w a, projDir w b, projDir w c] 0) := by
      let e : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
        { toFun := idx
          invFun := fun p ↦ ⟨p.1.1 - 1, by omega⟩
          left_inv := fun i ↦ Fin.ext (by simp [idx])
          right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (Fin.ext (by
            have : 0 < p.1 := Fin.pos_iff_ne_zero.mpr hp
            simp [idx]; omega)) }
      convert hli.comp e.symm e.symm.injective using 1
      ext p j
      fin_cases p <;> simp [e, idx]
    exact hli'
  rw [Fintype.linearIndependent_iff] at hlin_dep
  push Not at hlin_dep
  obtain ⟨g, hg0, hgne⟩ := hlin_dep
  have hsum_img : projDir w (g 0 • (b - a) + g 1 • (c - a)) = 0 := by
    rw [map_add, map_smul, map_smul, map_sub, map_sub]
    simpa [Fin.sum_univ_two] using hg0
  obtain ⟨t, ht⟩ := (mem_ker_projDir_iff w _).mp hsum_img
  have ht0 : t ≠ 0 := by
    intro ht_zero
    subst ht_zero
    rw [zero_smul] at ht
    have hgi := (Fintype.linearIndependent_iff.mp hlin_ind) g (by simpa [Fin.sum_univ_two] using ht)
    obtain ⟨i, hi⟩ := hgne
    exact hi (hgi i)
  apply hw
  have hsnoc : Fin.snoc w 1 = (t⁻¹ * g 0) • (b - a) + (t⁻¹ * g 1) • (c - a) := by
    have := congrArg (t⁻¹ • ·) ht
    rw [smul_smul, inv_mul_cancel₀ ht0, one_smul, smul_add, smul_smul, smul_smul] at this
    exact this.symm
  rw [hsnoc]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private lemma ker_disjoint_preserve_coplanar {d : ℕ} {K : Type*} [Field K] (w : Fin d → K)
    {a b c e : Fin (d + 1) → K}
    (habc : ¬ Collinear K ({a, b, c} : Set (Fin (d + 1) → K)))
    (he : e ∉ affineSpan K ({a, b, c} : Set (Fin (d + 1) → K)))
    (hw : Fin.snoc w 1 ∉ Submodule.span K ({b - a, c - a, e - a} : Set (Fin (d + 1) → K))) :
    ¬ Coplanar K ({projDir w a, projDir w b, projDir w c, projDir w e} : Set (Fin d → K)) := by
  have hlin_ind : LinearIndependent K ![b - a, c - a, e - a] :=
    linearIndependent_vsub_three habc he
  intro hcop
  have hfd : FiniteDimensional K (vectorSpan K
      ({projDir w a, projDir w b, projDir w c, projDir w e} : Set (Fin d → K))) :=
    hcop.finiteDimensional_vectorSpan
  have hle2 := hcop.finrank_le_two
  have hspan_le : Submodule.span K
      (Set.range ![projDir w b - projDir w a, projDir w c - projDir w a,
        projDir w e - projDir w a]) ≤
      vectorSpan K ({projDir w a, projDir w b, projDir w c, projDir w e} : Set (Fin d → K)) := by
    rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    fin_cases i
    · exact vsub_mem_vectorSpan K (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert _ _)
    · exact vsub_mem_vectorSpan K
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (Set.mem_insert _ _)
    · exact vsub_mem_vectorSpan K
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (Set.mem_insert _ _)
  have hfin_lt : Module.finrank K (Submodule.span K
      (Set.range ![projDir w b - projDir w a, projDir w c - projDir w a,
        projDir w e - projDir w a])) < 3 :=
    (Submodule.finrank_mono hspan_le).trans_lt (Nat.lt_succ_of_le hle2)
  have hdep : ¬ LinearIndependent K
      ![projDir w b - projDir w a, projDir w c - projDir w a, projDir w e - projDir w a] := by
    intro hli
    have hfin3 : Module.finrank K (Submodule.span K
        (Set.range ![projDir w b - projDir w a, projDir w c - projDir w a,
          projDir w e - projDir w a])) = 3 := by
      simpa using finrank_span_eq_card hli
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hg0, hgne⟩ := hdep
  have hsum_img : projDir w (g 0 • (b - a) + g 1 • (c - a) + g 2 • (e - a)) = 0 := by
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_sub, map_sub, map_sub]
    simpa [Fin.sum_univ_three] using hg0
  obtain ⟨t, ht⟩ := (mem_ker_projDir_iff w _).mp hsum_img
  have ht0 : t ≠ 0 := by
    intro ht_zero
    subst ht_zero
    rw [zero_smul] at ht
    have hgi := (Fintype.linearIndependent_iff.mp hlin_ind) g
      (by simpa [Fin.sum_univ_three] using ht)
    obtain ⟨i, hi⟩ := hgne
    exact hi (hgi i)
  apply hw
  have hsnoc : Fin.snoc w 1 =
      (t⁻¹ * g 0) • (b - a) + (t⁻¹ * g 1) • (c - a) + (t⁻¹ * g 2) • (e - a) := by
    have := congrArg (t⁻¹ • ·) ht
    rw [smul_smul, inv_mul_cancel₀ ht0, one_smul, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul] at this
    exact this.symm
  rw [hsnoc]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  · exact Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · exact Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _))))

/-- Generic linear projection from `K^{d + 1}` to `K^d` (`2 ≤ d`) preserving injectivity of a
finite point configuration and all non-collinear subsets. -/
theorem exists_generic_proj_collinear {d : ℕ} (hd : 2 ≤ d) {ι K : Type*} [Finite ι] [Field K]
    [CharZero K] (x : ι → (Fin (d + 1) → K)) (hx : Function.Injective x) :
    ∃ w : Fin d → K, Function.Injective (projDir w ∘ x) ∧
      ∀ s : Set ι, Collinear K ((projDir w ∘ x) '' s) → Collinear K (x '' s) := by
  classical
  let Bad := (ι × ι) ⊕ (ι × ι × ι)
  let Ws : Bad → Submodule K (Fin (d + 1) → K)
    | Sum.inl (i, j) => Submodule.span K {x i - x j}
    | Sum.inr (i, j, r) => Submodule.span K {x j - x i, x r - x i}
  have hWs : ∀ a, Module.finrank K (Ws a) ≤ d := by
    rintro (⟨i, j⟩ | ⟨i, j, r⟩)
    · exact (finrank_span_le_card ({x i - x j} : Set (Fin (d + 1) → K))).trans (by
        calc
          ({x i - x j} : Set (Fin (d + 1) → K)).toFinset.card ≤ 1 :=
            Finset.card_le_one.mpr (by simp)
          _ ≤ d := by omega)
    · exact (finrank_span_le_card ({x j - x i, x r - x i} : Set (Fin (d + 1) → K))).trans (by
        calc
          ({x j - x i, x r - x i} : Set (Fin (d + 1) → K)).toFinset.card ≤ 2 := by
            rw [Set.toFinset_insert]
            exact (Finset.card_insert_le _ _).trans (by simp)
          _ ≤ d := hd)
  obtain ⟨w, hw⟩ := exists_snoc_one_notMem_submodules Ws hWs
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hdiff : projDir w (x i - x j) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hij
    obtain ⟨c, hc⟩ := (mem_ker_projDir_iff w _).mp hdiff
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hne (hx (sub_eq_zero.mp hc))
    apply hw (Sum.inl (i, j))
    rw [show Fin.snoc w 1 = c⁻¹ • (x i - x j) from by
      have := congrArg (c⁻¹ • ·) hc
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
      exact this.symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro s hcol
    by_contra hnc
    obtain ⟨a, ⟨i₁, hi₁, rfl⟩, b, ⟨i₂, hi₂, rfl⟩, c, ⟨i₃, hi₃, rfl⟩, habc⟩ :=
      exists_triple_not_collinear_of_not_collinear hnc
    have hnot : ¬ Collinear K
        ({projDir w (x i₁), projDir w (x i₂), projDir w (x i₃)} : Set (Fin d → K)) :=
      ker_disjoint_preserve_collinear w habc (hw (Sum.inr (i₁, i₂, i₃)))
    apply hnot
    refine hcol.subset ?_
    rintro _ (rfl | rfl | rfl)
    · exact ⟨i₁, hi₁, rfl⟩
    · exact ⟨i₂, hi₂, rfl⟩
    · exact ⟨i₃, hi₃, rfl⟩

/-- Generic linear projection from `K^{d + 1}` to `K^d` (`3 ≤ d`) preserving injectivity,
non-collinearity, and non-coplanarity. -/
theorem exists_generic_proj_coplanar {d : ℕ} (hd : 3 ≤ d) {ι K : Type*} [Finite ι] [Field K]
    [CharZero K] (x : ι → (Fin (d + 1) → K)) (hx : Function.Injective x) :
    ∃ w : Fin d → K, Function.Injective (projDir w ∘ x) ∧
      (∀ s : Set ι, Collinear K ((projDir w ∘ x) '' s) → Collinear K (x '' s)) ∧
      (∀ s : Set ι, Coplanar K ((projDir w ∘ x) '' s) → Coplanar K (x '' s)) := by
  classical
  let Bad := (ι × ι) ⊕ (ι × ι × ι) ⊕ (ι × ι × ι × ι)
  let Ws : Bad → Submodule K (Fin (d + 1) → K)
    | Sum.inl (i, j) => Submodule.span K {x i - x j}
    | Sum.inr (Sum.inl (i, j, r)) => Submodule.span K {x j - x i, x r - x i}
    | Sum.inr (Sum.inr (i, j, r, l)) => Submodule.span K {x j - x i, x r - x i, x l - x i}
  have hWs : ∀ a, Module.finrank K (Ws a) ≤ d := by
    rintro (⟨i, j⟩ | ⟨i, j, r⟩ | ⟨i, j, r, l⟩)
    · exact (finrank_span_le_card ({x i - x j} : Set (Fin (d + 1) → K))).trans (by
        calc
          ({x i - x j} : Set (Fin (d + 1) → K)).toFinset.card ≤ 1 :=
            Finset.card_le_one.mpr (by simp)
          _ ≤ d := by omega)
    · exact (finrank_span_le_card ({x j - x i, x r - x i} : Set (Fin (d + 1) → K))).trans (by
        calc
          ({x j - x i, x r - x i} : Set (Fin (d + 1) → K)).toFinset.card ≤ 2 := by
            rw [Set.toFinset_insert]
            exact (Finset.card_insert_le _ _).trans (by simp)
          _ ≤ d := by omega)
    · exact (finrank_span_le_card
        ({x j - x i, x r - x i, x l - x i} : Set (Fin (d + 1) → K))).trans (by
        calc
          ({x j - x i, x r - x i, x l - x i} : Set (Fin (d + 1) → K)).toFinset.card ≤ 3 := by
            rw [Set.toFinset_insert, Set.toFinset_insert]
            exact (Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          _ ≤ d := hd)
  obtain ⟨w, hw⟩ := exists_snoc_one_notMem_submodules Ws hWs
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hdiff : projDir w (x i - x j) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hij
    obtain ⟨c, hc⟩ := (mem_ker_projDir_iff w _).mp hdiff
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [zero_smul] at hc; exact hne (hx (sub_eq_zero.mp hc))
    apply hw (Sum.inl (i, j))
    rw [show Fin.snoc w 1 = c⁻¹ • (x i - x j) from by
      have := congrArg (c⁻¹ • ·) hc
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
      exact this.symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro s hcol
    by_contra hnc
    obtain ⟨a, ⟨i₁, hi₁, rfl⟩, b, ⟨i₂, hi₂, rfl⟩, c, ⟨i₃, hi₃, rfl⟩, habc⟩ :=
      exists_triple_not_collinear_of_not_collinear hnc
    have hnot : ¬ Collinear K
        ({projDir w (x i₁), projDir w (x i₂), projDir w (x i₃)} : Set (Fin d → K)) :=
      ker_disjoint_preserve_collinear w habc (hw (Sum.inr (Sum.inl (i₁, i₂, i₃))))
    apply hnot
    refine hcol.subset ?_
    rintro _ (rfl | rfl | rfl)
    · exact ⟨i₁, hi₁, rfl⟩
    · exact ⟨i₂, hi₂, rfl⟩
    · exact ⟨i₃, hi₃, rfl⟩
  · intro s hcop
    by_contra hnc
    obtain ⟨a, ⟨i₁, hi₁, rfl⟩, b, ⟨i₂, hi₂, rfl⟩, c, ⟨i₃, hi₃, rfl⟩, e, ⟨i₄, hi₄, rfl⟩,
      habc, he⟩ := exists_quad_not_coplanar_of_not_coplanar hnc
    have hnot : ¬ Coplanar K
        ({projDir w (x i₁), projDir w (x i₂), projDir w (x i₃), projDir w (x i₄)} :
          Set (Fin d → K)) :=
      ker_disjoint_preserve_coplanar w habc he (hw (Sum.inr (Sum.inr (i₁, i₂, i₃, i₄))))
    apply hnot
    refine hcop.subset ?_
    rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨i₁, hi₁, rfl⟩
    · exact ⟨i₂, hi₂, rfl⟩
    · exact ⟨i₃, hi₃, rfl⟩
    · exact ⟨i₄, hi₄, rfl⟩

/-- If `w` preserves non-collinearity under `projDir w`, then `SatisfiesLineCond` transfers from
`x` to `projDir w ∘ x`. -/
theorem satisfiesLineCond_projDir {d n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin (d + 1) → K)) (w : Fin d → K)
    (hcol : ∀ s : Set ι, Collinear K ((projDir w ∘ x) '' s) → Collinear K (x '' s))
    (hline : SatisfiesLineCond (d + 1) n m x) :
    SatisfiesLineCond d n m (projDir w ∘ x) := by
  classical
  intro L hL
  let s : Set ι := {i : ι | projDir w (x i) ∈ L}
  have hs_col : Collinear K ((projDir w ∘ x) '' s) := by
    rw [collinear_iff_rank_le_one]
    have hdir : vectorSpan K ((projDir w ∘ x) '' s) ≤ L.direction := by
      rw [← direction_affineSpan]
      refine AffineSubspace.direction_le (affineSpan_le.mpr ?_)
      rintro _ ⟨i, hi, rfl⟩
      exact hi
    calc
      Module.rank K (vectorSpan K ((projDir w ∘ x) '' s)) ≤ Module.rank K L.direction :=
        Submodule.rank_mono hdir
      _ = (Module.finrank K L.direction : Cardinal) := (Module.finrank_eq_rank K L.direction).symm
      _ = 1 := by rw [hL]; simp
  have hx_col : Collinear K (x '' s) := hcol s hs_col
  rcases (Set.eq_empty_or_nonempty (x '' s)) with hemp | ⟨p₀, hp₀⟩
  · have hcnt0 : affineSubspaceCount m (projDir w ∘ x) L = 0 := by
      rw [affineSubspaceCount_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : projDir w (x i) ∉ L := fun him ↦ by
        have hmem : x i ∈ (x '' s) := ⟨i, him, rfl⟩
        rw [hemp] at hmem
        exact hmem
      simp [hi]
    omega
  · obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₀).mp hx_col
    let v' : Fin (d + 1) → K := if v = 0 then Pi.single 0 1 else v
    have hv'_ne : v' ≠ 0 := by
      by_cases hv0 : v = 0
      · simp only [v', hv0, ↓reduceIte]
        intro h0
        have := congrFun h0 0
        simp at this
      · simp [v', hv0]
    let L' : AffineSubspace K (Fin (d + 1) → K) := AffineSubspace.mk' p₀ (K ∙ v')
    have hL' : Module.finrank K L'.direction = 1 := by
      rw [AffineSubspace.direction_mk', finrank_span_singleton hv'_ne]
    have hsub : ∀ i, projDir w (x i) ∈ L → x i ∈ L' := fun i hi ↦ by
      obtain ⟨r, hr⟩ := hv (x i) ⟨i, hi, rfl⟩
      rw [AffineSubspace.mem_mk', vsub_eq_sub]
      by_cases hv0 : v = 0
      · have hxp : x i = p₀ := by simpa [hv0] using hr
        rw [hxp, sub_self]
        exact Submodule.zero_mem _
      · have hxp : x i - p₀ = r • v := by rw [hr, vadd_eq_add, add_sub_cancel_right]
        rw [hxp]
        exact Submodule.mem_span_singleton.mpr ⟨r, by simp [v', hv0]⟩
    have hle : affineSubspaceCount m (projDir w ∘ x) L ≤ affineSubspaceCount m x L' := by
      rw [affineSubspaceCount_def, affineSubspaceCount_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hsub i h1) h2
      · exact Nat.zero_le _
      · exact le_rfl
    exact hle.trans (hline L' hL')

/-- If `w` preserves non-collinearity and non-coplanarity under `projDir w`, then
`SatisfiesConicCond` (together with `SatisfiesLineCond`) transfers from `x` to `projDir w ∘ x`. -/
theorem satisfiesConicCond_projDir {d n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin (d + 1) → K)) (w : Fin d → K)
    (hcol : ∀ s : Set ι, Collinear K ((projDir w ∘ x) '' s) → Collinear K (x '' s))
    (hcop : ∀ s : Set ι, Coplanar K ((projDir w ∘ x) '' s) → Coplanar K (x '' s))
    (hline : SatisfiesLineCond (d + 1) n m x) (hconic : SatisfiesConicCond (d + 1) n m x) :
    SatisfiesConicCond d n m (projDir w ∘ x) := by
  classical
  intro φ hφ β hβ
  let s : Set ι := {i : ι | OnPlaneCurve φ β (projDir w (x i))}
  by_cases hs_col : Collinear K ((projDir w ∘ x) '' s)
  · have hx_col : Collinear K (x '' s) := hcol s hs_col
    rcases (Set.eq_empty_or_nonempty (x '' s)) with hemp | ⟨p₀, hp₀⟩
    · have hcnt0 : planeCurveCount m (projDir w ∘ x) φ β = 0 := by
        rw [planeCurveCount_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : ¬ OnPlaneCurve φ β (projDir w (x i)) := fun him ↦ by
          have hmem : x i ∈ (x '' s) := ⟨i, him, rfl⟩
          rw [hemp] at hmem
          exact hmem
        simp [hi]
      omega
    · obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₀).mp hx_col
      let v' : Fin (d + 1) → K := if v = 0 then Pi.single 0 1 else v
      have hv'_ne : v' ≠ 0 := by
        by_cases hv0 : v = 0
        · simp only [v', hv0, ↓reduceIte]; intro h0; have := congrFun h0 0; simp at this
        · simp [v', hv0]
      let L' : AffineSubspace K (Fin (d + 1) → K) := AffineSubspace.mk' p₀ (K ∙ v')
      have hL' : Module.finrank K L'.direction = 1 := by
        rw [AffineSubspace.direction_mk', finrank_span_singleton hv'_ne]
      have hsub : ∀ i, OnPlaneCurve φ β (projDir w (x i)) → x i ∈ L' := fun i hi ↦ by
        obtain ⟨r, hr⟩ := hv (x i) ⟨i, hi, rfl⟩
        rw [AffineSubspace.mem_mk', vsub_eq_sub]
        by_cases hv0 : v = 0
        · have hxp : x i = p₀ := by simpa [hv0] using hr
          rw [hxp, sub_self]; exact Submodule.zero_mem _
        · have hxp : x i - p₀ = r • v := by rw [hr, vadd_eq_add, add_sub_cancel_right]
          rw [hxp]; exact Submodule.mem_span_singleton.mpr ⟨r, by simp [v', hv0]⟩
      have hle : planeCurveCount m (projDir w ∘ x) φ β ≤ affineSubspaceCount m x L' := by
        rw [planeCurveCount_def, affineSubspaceCount_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hsub i h1) h2
        · exact Nat.zero_le _
        · exact le_rfl
      exact hle.trans ((hline L' hL').trans (by omega))
  · have hs_cop : Coplanar K ((projDir w ∘ x) '' s) := by
      rw [Coplanar]
      have hsub_rng : ((projDir w ∘ x) '' s) ⊆ Set.range φ := by
        rintro _ ⟨i, ⟨u, hu, _⟩, rfl⟩
        exact ⟨u, hu⟩
      have hdir : vectorSpan K ((projDir w ∘ x) '' s) ≤ LinearMap.range φ.linear := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
        rcases hsub_rng hp₁ with ⟨v₁, hv₁⟩
        rcases hsub_rng hp₂ with ⟨v₂, hv₂⟩
        refine ⟨v₁ - v₂, ?_⟩
        change _ = p₁ -ᵥ p₂
        rw [map_sub, vsub_eq_sub, ← hv₁, ← hv₂]
        have heq1 := φ.map_vadd 0 v₁
        have heq2 := φ.map_vadd 0 v₂
        simp only [vadd_eq_add, add_zero] at heq1 heq2
        rw [heq1, heq2]
        abel
      have hfin : Module.finrank K (LinearMap.range φ.linear) ≤ 2 :=
        (LinearMap.finrank_range_le φ.linear).trans (by simp)
      calc
        Module.rank K (vectorSpan K ((projDir w ∘ x) '' s))
            ≤ Module.rank K (LinearMap.range φ.linear) := Submodule.rank_mono hdir
        _ = (Module.finrank K (LinearMap.range φ.linear) : Cardinal) :=
          (Module.finrank_eq_rank K _).symm
        _ ≤ 2 := by exact_mod_cast hfin
    have hx_cop : Coplanar K (x '' s) := hcop s hs_cop
    have hx_ncol : ¬ Collinear K (x '' s) := fun hc ↦ hs_col (by
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hc ⊢
      obtain ⟨p₀, v, hv⟩ := hc
      refine ⟨projDir w p₀, projDir w v, fun q ⟨i, hi, hq⟩ ↦ ?_⟩
      obtain ⟨r, hr⟩ := hv (x i) ⟨i, hi, rfl⟩
      refine ⟨r, ?_⟩
      rw [← hq]
      change projDir w (x i) = r • projDir w v + projDir w p₀
      rw [hr, vadd_eq_add, map_add, map_smul])
    obtain ⟨a, ha, b, hb, c, hc, habc⟩ := exists_triple_not_collinear_of_not_collinear hx_ncol
    have hspan_sub : x '' s ⊆ (affineSpan K ({a, b, c} : Set (Fin (d + 1) → K)) : Set _) := by
      intro p hp
      by_contra hnot
      have hfd : FiniteDimensional K (vectorSpan K (x '' s)) := hx_cop.finiteDimensional_vectorSpan
      have hle2 := hx_cop.finrank_le_two
      have hlin4 := linearIndependent_vsub_three habc hnot
      have hsub_sp : Submodule.span K (Set.range ![b - a, c - a, p - a]) ≤
          vectorSpan K (x '' s) := by
        rw [Submodule.span_le]
        rintro v ⟨i, rfl⟩
        fin_cases i
        · exact vsub_mem_vectorSpan K hb ha
        · exact vsub_mem_vectorSpan K hc ha
        · exact vsub_mem_vectorSpan K hp ha
      have h3 : 3 ≤ Module.finrank K (vectorSpan K (x '' s)) := by
        have hsp : Module.finrank K (Submodule.span K (Set.range ![b - a, c - a, p - a])) = 3 := by
          simpa using finrank_span_eq_card hlin4
        exact hsp ▸ Submodule.finrank_mono hsub_sp
      omega
    let ψ_lin : (Fin 2 → K) →ₗ[K] (Fin (d + 1) → K) :=
      { toFun := fun u ↦ u 0 • (b - a) + u 1 • (c - a)
        map_add' := fun u₁ u₂ ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun r u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← smul_smul, smul_add] }
    have hlin2 : LinearIndependent K ![b - a, c - a] := linearIndependent_vsub_two habc
    have hψ_lin_inj : Function.Injective ψ_lin := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h0 := (Fintype.linearIndependent_iff.mp hlin2) u
        (by simpa [ψ_lin, Fin.sum_univ_two] using hu)
      exact funext h0
    let ψ : (Fin 2 → K) →ᵃ[K] (Fin (d + 1) → K) :=
      { toFun := fun u ↦ a + ψ_lin u
        linear := ψ_lin
        map_vadd' := fun u v ↦ by simp only [vadd_eq_add, map_add]; abel }
    have hψ_inj : Function.Injective ψ := fun u v huv ↦ hψ_lin_inj (by
      have := congrArg (· - a) huv; simpa [ψ] using this)
    have hrange_ψ : Set.range ψ = (affineSpan K ({a, b, c} : Set (Fin (d + 1) → K)) : Set _) := by
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        have hveq : ψ u = (u 0 • (b - a) + u 1 • (c - a)) +ᵥ a := by
          simp [ψ, ψ_lin, vadd_eq_add, add_comm]
        rw [hveq]
        have hba : b - a ∈ (affineSpan K ({a, b, c} : Set (Fin (d + 1) → K))).direction := by
          rw [direction_affineSpan]; exact vsub_mem_vectorSpan K (by simp) (by simp)
        have hca : c - a ∈ (affineSpan K ({a, b, c} : Set (Fin (d + 1) → K))).direction := by
          rw [direction_affineSpan]; exact vsub_mem_vectorSpan K (by simp) (by simp)
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hba) (Submodule.smul_mem _ _ hca))
          (subset_affineSpan K _ (by simp))
      · intro hz
        have hdir : z - a ∈ vectorSpan K ({a, b, c} : Set (Fin (d + 1) → K)) := by
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction hz (subset_affineSpan K _ (by simp))
        have hsp_le : vectorSpan K ({a, b, c} : Set (Fin (d + 1) → K)) ≤
            Submodule.span K (Set.range ![b - a, c - a]) := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨p, hp, q, hq, rfl⟩
          have hp_sub : p - a ∈ Submodule.span K (Set.range ![b - a, c - a]) := by
            rcases hp with rfl | rfl | rfl
            · simp
            · exact Submodule.subset_span ⟨0, rfl⟩
            · exact Submodule.subset_span ⟨1, rfl⟩
          have hq_sub : q - a ∈ Submodule.span K (Set.range ![b - a, c - a]) := by
            rcases hq with rfl | rfl | rfl
            · simp
            · exact Submodule.subset_span ⟨0, rfl⟩
            · exact Submodule.subset_span ⟨1, rfl⟩
          change p -ᵥ q ∈ _
          rw [show p -ᵥ q = (p - a) - (q - a) by simp [vsub_eq_sub]]
          exact Submodule.sub_mem _ hp_sub hq_sub
        obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hsp_le hdir)
        refine ⟨u, ?_⟩
        have hveq : ψ u = a + (u 0 • (b - a) + u 1 • (c - a)) := rfl
        rw [hveq, (by simpa [Fin.sum_univ_two] using hu : u 0 • (b - a) + u 1 • (c - a) = z - a)]
        abel
    obtain ⟨i₁, hi₁, ha_eq⟩ := ha
    obtain ⟨i₂, hi₂, hb_eq⟩ := hb
    obtain ⟨i₃, hi₃, hc_eq⟩ := hc
    obtain ⟨uₐ, huₐ, -⟩ := hi₁
    obtain ⟨u_b, hu_b, -⟩ := hi₂
    obtain ⟨u_c, hu_c, -⟩ := hi₃
    rw [ha_eq] at huₐ
    rw [hb_eq] at hu_b
    rw [hc_eq] at hu_c
    have hcol_proj : ¬ Collinear K ({projDir w a, projDir w b, projDir w c} : Set (Fin d → K)) := by
      intro hc_proj
      apply habc
      have hset : ({projDir w a, projDir w b, projDir w c} : Set (Fin d → K)) =
          (projDir w ∘ x) '' ({i₁, i₂, i₃} : Set ι) := by
        ext q
        simp [ha_eq, hb_eq, hc_eq]
      have hset' : ({a, b, c} : Set (Fin (d + 1) → K)) = x '' ({i₁, i₂, i₃} : Set ι) := by
        ext q
        simp [ha_eq, hb_eq, hc_eq]
      rw [hset] at hc_proj
      rw [hset']
      exact hcol _ hc_proj
    have hproj_lin2 : LinearIndependent K ![projDir w b - projDir w a, projDir w c - projDir w a] :=
      linearIndependent_vsub_two hcol_proj
    let e_aff_lin : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
      { toFun := fun u ↦ u 0 • (u_b - uₐ) + u 1 • (u_c - uₐ)
        map_add' := fun u₁ u₂ ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun r u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← smul_smul, smul_add] }
    let e_aff : (Fin 2 → K) →ᵃ[K] (Fin 2 → K) :=
      { toFun := fun u ↦ uₐ + e_aff_lin u
        linear := e_aff_lin
        map_vadd' := fun u v ↦ by simp only [vadd_eq_add, map_add]; abel }
    have hcomp_eq (u : Fin 2 → K) : φ (e_aff u) = projDir w (ψ u) := by
      have hφ_add (p v : Fin 2 → K) : φ (p + v) = φ p + φ.linear v := by
        simpa [vadd_eq_add, add_comm] using φ.map_vadd p v
      have hφ_diff (p q : Fin 2 → K) : φ.linear (p - q) = φ p - φ q := by
        have := φ.map_vadd q (p - q)
        simp only [vadd_eq_add, sub_add_cancel] at this
        exact eq_sub_of_add_eq this.symm
      calc
        φ (e_aff u) = φ uₐ + φ.linear (u 0 • (u_b - uₐ) + u 1 • (u_c - uₐ)) := by
          dsimp only [e_aff, e_aff_lin]
          exact hφ_add uₐ _
        _ = φ uₐ + (u 0 • (φ u_b - φ uₐ) + u 1 • (φ u_c - φ uₐ)) := by
          rw [map_add, map_smul, map_smul, hφ_diff, hφ_diff]
        _ = projDir w a + (u 0 • (projDir w b - projDir w a) +
              u 1 • (projDir w c - projDir w a)) := by
          rw [huₐ, hu_b, hu_c]
        _ = projDir w (ψ u) := by
          simp [ψ, ψ_lin, map_add, map_smul, map_sub]
    have he_inj_lin : Function.Injective e_aff_lin := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h0 : projDir w (ψ u) = projDir w (ψ 0) := by
        rw [← hcomp_eq u, ← hcomp_eq 0]
        have hu' : e_aff u = e_aff 0 := by simp [e_aff, hu]
        rw [hu']
      have hsub0 : projDir w (ψ u - ψ 0) = 0 := by rw [map_sub, h0, sub_self]
      have hlin0 : u 0 • (projDir w b - projDir w a) + u 1 • (projDir w c - projDir w a) = 0 := by
        simpa [ψ, ψ_lin, map_add, map_smul, map_sub] using hsub0
      exact funext ((Fintype.linearIndependent_iff.mp hproj_lin2) u
        (by simpa [Fin.sum_univ_two] using hlin0))
    have he_surj_lin := LinearMap.injective_iff_surjective.mp he_inj_lin
    let e_lin : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
      LinearEquiv.ofBijective e_aff_lin ⟨he_inj_lin, he_surj_lin⟩
    let e : (Fin 2 → K) ≃ᵃ[K] (Fin 2 → K) :=
      e_lin.toAffineEquiv.trans (AffineEquiv.vaddConst K uₐ)
    have he_eq (u : Fin 2 → K) : e u = e_aff u := by
      ext j
      have he_lin : e_lin u = e_aff_lin u := rfl
      change (e_lin u +ᵥ uₐ) j = e_aff u j
      rw [he_lin, vadd_eq_add, add_comm]
      rfl
    let β' : MvPolynomial (Fin 2) K := affinePullback e β
    have hβ' : β'.totalDegree = 2 := by simpa [β'] using hβ
    have hsub_conic : ∀ i, OnPlaneCurve φ β (projDir w (x i)) → OnPlaneCurve ψ β' (x i) := by
      intro i hi
      have hmem_span : x i ∈ (affineSpan K ({a, b, c} : Set (Fin (d + 1) → K)) : Set _) :=
        hspan_sub ⟨i, hi, rfl⟩
      rw [← hrange_ψ] at hmem_span
      obtain ⟨u, hu⟩ := hmem_span
      obtain ⟨v, hv_eq, hv_eval⟩ := hi
      have hφ_eq : φ v = φ (e u) := by
        rw [hv_eq, ← hu, he_eq u, hcomp_eq u]
      have hve : v = e u := hφ hφ_eq
      refine ⟨u, hu, ?_⟩
      rw [eval_affinePullback, ← hve]
      exact hv_eval
    have hle : planeCurveCount m (projDir w ∘ x) φ β ≤ planeCurveCount m x ψ β' := by
      rw [planeCurveCount_def, planeCurveCount_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hsub_conic i h1) h2
      · exact Nat.zero_le _
      · exact le_rfl
    exact hle.trans (hconic ψ hψ_inj β' hβ')

end GenericProjections

end Papers.arxiv_2509_14359
