module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20398.FourFermiWick
public import Papers.arxiv_2510_20398.GenuineQuarticAction
public import Papers.arxiv_2510_20398.TensorGaussian

import all Papers.arxiv_2510_20398.GenuineQuarticAction
import all Papers.arxiv_2510_20398.ParallelTransverse
import all Papers.arxiv_2510_20398.TensorGaussian
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Tensor Gaussian Integration, Cross-Term Vanishing, and Appendix D Splitting

Formalizes random tensor `T` Gaussian integration (`§5.1`, `§8.2`) and Appendix D superfield
Jacobian splitting (`arXiv:2510.20398v1`) under standard Lean axioms (`§5.1` `main.tex:596–640`,
`§5.3` `main.tex:914–922`, `§8.2` `main.tex:1440–1512`, App. D `main.tex:2292–2332`). Errata: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_20398
open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

/-! ### 1. Cauchy–Binet Identity and Combinatorial / Determinant Collapse Helpers -/

private lemma sum_pull_4 {S A B C D M : Type*} [Fintype S] [AddCommMonoid M] (sa : Finset A)
    (sb : A → Finset B) (sc : Finset C) (sd : C → Finset D) (f : S → A → B → C → D → M) :
    (∑ s : S, ∑ a ∈ sa, ∑ b ∈ sb a, ∑ c ∈ sc, ∑ d ∈ sd c, f s a b c d) =
      ∑ a ∈ sa, ∑ b ∈ sb a, ∑ c ∈ sc, ∑ d ∈ sd c, ∑ s : S, f s a b c d := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma card_perm_one_eq {p : ℕ} (hp : 1 ≤ p) (i₀ i : Fin p) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = i).card = (p - 1).factorial := by
  have hfib (j : Fin p) : (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = j).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = i).card :=
    Finset.card_bij (fun σ _ ↦ Equiv.swap i j * σ) (fun σ hσ ↦ by simp_all)
      (fun _ _ _ _ ↦ mul_left_cancel) (fun σ hσ ↦ ⟨Equiv.swap i j * σ, by simp_all, by simp⟩)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin p))))
    (t := (Finset.univ : Finset (Fin p))) (f := fun σ ↦ σ i₀) (fun _ _ ↦ Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hfib, Finset.sum_const,
    smul_eq_mul] at hsum
  have hfac : p.factorial = p * (p - 1).factorial := by
    cases p with | zero => omega | succ n => simp [Nat.factorial_succ]
  exact Nat.eq_of_mul_eq_mul_left hp (hsum.symm.trans hfac)

/-- **Cauchy–Binet identity** for strictly increasing basis forms `basisAlt N p s`:
`∑ s : Fin p ↪o Fin N, basisAlt N p s u * basisAlt N p s w = det (⟪u k, w l⟫_ℝ)`. -/
theorem sum_basisAlt_mul {N p : ℕ} (u w : Fin p → EuclideanSpace ℝ (Fin N)) :
    ∑ s : Fin p ↪o Fin N, basisAlt N p s u * basisAlt N p s w =
      (Matrix.of fun k l : Fin p ↦ ⟪u k, w l⟫_ℝ).det := by
  have hg : (Matrix.of fun k l : Fin p ↦ ⟪u k, w l⟫_ℝ) =
      Matrix.of (fun k a ↦ u k a) * (Matrix.of (fun k a ↦ w k a)).transpose :=
    Matrix.ext fun k l ↦ by simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [hg, TauCeti.det_mul_transpose_eq_sum_plucker_mul]
  exact Fintype.sum_equiv (Set.powersetCard.ofFinEmbEquiv (I := Fin N) (n := p)) _ _ fun s ↦ by
    simp only [TauCeti.plucker_apply, Equiv.symm_apply_apply, basisAlt_apply]

/-- Unordered tuple Cauchy–Binet identity: summing minor products over all `Fin p → Fin N`
multiplies the Gram determinant by `p!`. -/
theorem sum_unordered_det_mul_eq_factorial_mul_det {N p : ℕ}
    (u w : Fin p → EuclideanSpace ℝ (Fin N)) :
    ∑ f : Fin p → Fin N, (Matrix.of fun k l : Fin p ↦ u k (f l)).det *
        (Matrix.of fun k l : Fin p ↦ w k (f l)).det =
      (p.factorial : ℝ) * (Matrix.of fun k l : Fin p ↦ ⟪u k, w l⟫_ℝ).det := by
  rw [sum_inj_orderEmb_perm _ fun f hf ↦ by
    obtain ⟨_, _, heq, hne⟩ := by simpa only [Function.Injective, not_forall] using hf
    rw [Matrix.det_zero_of_column_eq hne (fun k ↦ by simp [heq]), zero_mul]]
  have hterm (s : Fin p ↪o Fin N) (σ : Equiv.Perm (Fin p)) : (Matrix.of fun k l : Fin p ↦
      u k ((s ∘ σ) l)).det * (Matrix.of fun k l : Fin p ↦ w k ((s ∘ σ) l)).det =
      basisAlt N p s u * basisAlt N p s w := by
    change ((Matrix.of fun k l ↦ u k (s l)).submatrix id σ).det *
      ((Matrix.of fun k l ↦ w k (s l)).submatrix id σ).det = _
    rw [Matrix.det_permute', Matrix.det_permute', ← basisAlt_apply, ← basisAlt_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_basisAlt_mul]

/-- **Cross-term vanishing** (`eq:tensor-averaging-with-par-perp`, `main.tex:627`): if `u` and `w`
are orthogonal to all `v j`, then for any `a ≠ b`, the `basisAlt` inner product between
`Function.update v i (lam i)` and `Function.update (Function.update v a (u a)) b (w b)`
vanishes. -/
theorem sum_basisAlt_update_mul_update_two_eq_zero {N p : ℕ}
    {v u w lam : Fin p → EuclideanSpace ℝ (Fin N)}
    (hu : ∀ k j : Fin p, ⟪u k, v j⟫_ℝ = 0) (hw : ∀ k j : Fin p, ⟪w k, v j⟫_ℝ = 0)
    (i : Fin p) {a b : Fin p} (hab : a ≠ b) :
    ∑ s : Fin p ↪o Fin N, basisAlt N p s (Function.update v i (lam i)) *
        basisAlt N p s (Function.update (Function.update v a (u a)) b (w b)) = 0 := by
  rw [sum_basisAlt_mul, Matrix.det_apply']; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases ha : σ a = i
  · rw [Finset.prod_eq_zero (Finset.mem_univ b) (by
      simp [Function.update_of_ne (fun h ↦ hab (σ.injective (ha.trans h.symm))),
        real_inner_comm, hw]), mul_zero]
  · rw [Finset.prod_eq_zero (Finset.mem_univ a) (by
      simp [Function.update_of_ne hab, Function.update_of_ne ha, real_inner_comm, hu]), mul_zero]

private def twoSumEquiv {p : ℕ} {i j : Fin p} (hij : i ≠ j) :
    Fin 2 ⊕ {k : Fin p // k ≠ i ∧ k ≠ j} ≃ Fin p where
  toFun | Sum.inl 0 => i | Sum.inl 1 => j | Sum.inr k => k.1
  invFun k := if hi : k = i then Sum.inl 0
    else if hj : k = j then Sum.inl 1 else Sum.inr ⟨k, hi, hj⟩
  left_inv | Sum.inl a => by fin_cases a <;> simp [hij.symm]
           | Sum.inr ⟨_, hi, hj⟩ => by simp [hi, hj]
  right_inv k := by by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj, hij.symm]

private lemma sum_basisAlt_update_two_mul_diag {N p m : ℕ} (νSq : ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} {b : Fin m → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ a : Fin m, ∀ j : Fin p, ⟪b a, v j⟫_ℝ = 0) (hb : Orthonormal ℝ b)
    (hgram : gramMatrix v = νSq • 1) {i j : Fin p} (hij : i ≠ j) (a a' c c' : Fin m) :
    ∑ s : Fin p ↪o Fin N, basisAlt N p s (Function.update (Function.update v i (b a)) j (b a')) *
        basisAlt N p s (Function.update (Function.update v i (b c)) j (b c')) =
      νSq ^ (p - 2) * ((if a = c then (1 : ℝ) else 0) * (if a' = c' then 1 else 0) -
        (if a = c' then 1 else 0) * (if a' = c then 1 else 0)) := by
  let u := Function.update (Function.update v i (b a)) j (b a')
  let w := Function.update (Function.update v i (b c)) j (b c')
  have hvb l x : ⟪v l, b x⟫_ℝ = 0 := by rw [real_inner_comm, horth x l]
  have hbb := orthonormal_iff_ite.mp hb; let e := twoSumEquiv hij
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![if a = c then 1 else 0, if a = c' then 1 else 0],
    ![if a' = c then 1 else 0, if a' = c' then 1 else 0]]
  have hM : (Matrix.of fun k l : Fin p ↦ ⟪u k, w l⟫_ℝ).submatrix e e =
      Matrix.fromBlocks A 0 0 (νSq • 1) := by
    ext x y; rcases x with x | ⟨k, hki, hkj⟩ <;> rcases y with y | ⟨l, hli, hlj⟩
    · fin_cases x <;> fin_cases y <;> simp [e, twoSumEquiv, u, w, hij, hbb, A, Matrix.fromBlocks]
    · fin_cases x <;> simp [e, twoSumEquiv, u, w, hij, hli, hlj, horth, Matrix.fromBlocks]
    · fin_cases y <;> simp [e, twoSumEquiv, u, w, hij, hki, hkj, hvb, Matrix.fromBlocks]
    · simp [e, twoSumEquiv, u, w, hki, hkj, hli, hlj, inner_eq_ite_of_gram hgram, Matrix.one_apply,
        Subtype.ext_iff, Matrix.fromBlocks]
  have hcard : Fintype.card {k : Fin p // k ≠ i ∧ k ≠ j} = p - 2 := by
    have hc := Fintype.card_congr e; simp only [Fintype.card_sum, Fintype.card_fin] at hc; omega
  rw [sum_basisAlt_mul u w, ← Matrix.det_submatrix_equiv_self e, hM, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Matrix.det_one, mul_one, hcard, Matrix.det_fin_two, mul_comm]; rfl

private lemma sum_basisAlt_update_two_mul_off {N p m : ℕ} {νSq : ℝ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} {b : Fin m → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ a : Fin m, ∀ j : Fin p, ⟪b a, v j⟫_ℝ = 0) (hgram : gramMatrix v = νSq • 1)
    {i j i' j' : Fin p} (hij' : i' ≠ j') (h1 : ¬ (i = i' ∧ j = j')) (h2 : ¬ (i = j' ∧ j = i'))
    (a a' c c' : Fin m) :
    ∑ s : Fin p ↪o Fin N, basisAlt N p s (Function.update (Function.update v i (b a)) j (b a')) *
        basisAlt N p s (Function.update (Function.update v i' (b c)) j' (b c')) = 0 := by
  rw [sum_basisAlt_mul]; have hvb l x : ⟪v l, b x⟫_ℝ = 0 := by rw [real_inner_comm, horth x l]
  have hz r (hri : r ≠ i) (hrj : r ≠ j) (hr : r = i' ∨ r = j') : (Matrix.of fun k l : Fin p ↦
      ⟪Function.update (Function.update v i (b a)) j (b a') k,
        Function.update (Function.update v i' (b c)) j' (b c') l⟫_ℝ).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero r fun l ↦ by
      simp only [Matrix.of_apply, Function.update_of_ne hrj, Function.update_of_ne hri]
      by_cases hl1 : l = j'
      · subst hl1; simp [hvb]
      · by_cases hl2 : l = i'
        · subst hl2; simp [hij', hvb]
        · rcases hr with rfl | rfl <;>
            simp [hl1, hl2, inner_eq_ite_of_gram hgram, Ne.symm hl1, Ne.symm hl2]
  by_cases hi1 : i' = i
  · by_cases hj1 : j' = i
    · exact absurd (hi1.trans hj1.symm) hij'
    · exact hz j' hj1 (fun h ↦ h1 ⟨hi1.symm, h.symm⟩) (Or.inr rfl)
  · by_cases hi2 : i' = j
    · by_cases hj1 : j' = i
      · exact absurd ⟨hj1.symm, hi2.symm⟩ h2
      · exact hz j' hj1 (fun h ↦ hij' (hi2.trans h.symm)) (Or.inr rfl)
    · exact hz i' hi1 hi2 (Or.inl rfl)

private lemma sum_quad_two_collapse {α : Type*} [AddCommGroup α] {p : ℕ}
    (F : Fin p → Fin p → Fin p → Fin p → α) (hz : ∀ i j i' j' : Fin p, i ≠ j → i' ≠ j' →
      ¬ (i = i' ∧ j = j') → ¬ (i = j' ∧ j = i') → F i j i' j' = 0) :
    (∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
      ∑ i' : Fin p, ∑ j' ∈ (Finset.univ : Finset (Fin p)).erase i', F i j i' j') =
      ∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i, (F i j i j + F i j j i) := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have h1 : (∑ j' ∈ Finset.univ.erase i, F i j i j') = F i j i j := Finset.sum_eq_single j
    (fun _ hj' h ↦ hz i j i _ hij (Finset.ne_of_mem_erase hj').symm (fun q ↦ h q.2.symm)
      (fun q ↦ hij q.2.symm)) (fun q ↦ absurd hj q)
  have h2 : (∑ j' ∈ Finset.univ.erase j, F i j j j') = F i j j i := Finset.sum_eq_single i
    (fun _ hj' h ↦ hz i j j _ hij (Finset.ne_of_mem_erase hj').symm (fun q ↦ hij q.1)
      (fun q ↦ h q.1.symm)) (fun q ↦ absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) q)
  have h3 : ∑ i' ∈ (Finset.univ.erase i).erase j, ∑ j' ∈ Finset.univ.erase i', F i j i' j' = 0 :=
    Finset.sum_eq_zero fun _ hi' ↦ Finset.sum_eq_zero fun _ hj' ↦ hz i j _ _ hij
      (Finset.ne_of_mem_erase hj').symm (fun q ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp
        hi').2).1 q.1.symm) (fun q ↦ (Finset.mem_erase.mp hi').1 q.2.symm)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), h1, ← Finset.add_sum_erase
    (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩), h2, h3, add_zero]

private lemma sum_basisAlt_quad_collapse {N p m : ℕ} {𝕜 M : Type*} [CommRing 𝕜] [Ring M]
    [Module 𝕜 M] [SMulCommClass 𝕜 M M] [IsScalarTower 𝕜 M M] (cast : ℝ →+* 𝕜) (νSq : ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} {b : Fin m → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ a : Fin m, ∀ j : Fin p, ⟪b a, v j⟫_ℝ = 0) (hb : Orthonormal ℝ b)
    (hgram : gramMatrix v = νSq • 1) (F : Fin p → Fin p → Fin m → Fin m → M) :
    (∑ s : Fin p ↪o Fin N, (∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
      ∑ a : Fin m, ∑ a' : Fin m, cast (basisAlt N p s (Function.update (Function.update v i
        (b a)) j (b a'))) • F i j a a') ^ 2) =
      cast (νSq ^ (p - 2)) • ∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
        ∑ a : Fin m, ∑ a' : Fin m, (F i j a a' * F i j a a' - F i j a a' * F i j a' a +
          F i j a a' * F j i a' a - F i j a a' * F j i a a') := by
  let bC (s : Fin p ↪o Fin N) (i j : Fin p) (a a' : Fin m) : ℝ :=
    basisAlt N p s (Function.update (Function.update v i (b a)) j (b a'))
  let T (s : Fin p ↪o Fin N) (i j : Fin p) : M :=
    ∑ a : Fin m, ∑ a' : Fin m, cast (bC s i j a a') • F i j a a'
  have hcol : (∑ s : Fin p ↪o Fin N, (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, T s i j) ^ 2) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ i', ∑ j' ∈ Finset.univ.erase i', ∑ a, ∑ a', ∑ c, ∑ c',
        cast (∑ s, bC s i j a a' * bC s i' j' c c') • (F i j a a' * F i' j' c c') := by
    simp_rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [sum_pull_4 Finset.univ (fun _ ↦ Finset.univ.erase _) Finset.univ
      (fun _ ↦ Finset.univ.erase _)]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [T, Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
    rw [sum_pull_4 Finset.univ (fun _ ↦ Finset.univ) Finset.univ (fun _ ↦ Finset.univ)]
    simp_rw [← Finset.sum_smul, ← map_sum]
  rw [hcol, sum_quad_two_collapse _ fun i j i' j' _ hij' h1 h2 ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by rw [sum_basisAlt_update_two_mul_off horth hgram hij' h1 h2,
      map_zero, zero_smul], Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hd (a a' : Fin m) (g : Fin m → Fin m → M) : (∑ c, ∑ c', cast (νSq ^ (p - 2) *
      ((if a = c then (1 : ℝ) else 0) * (if a' = c' then 1 else 0) - (if a = c' then 1 else 0) *
      (if a' = c then 1 else 0))) • g c c') = cast (νSq ^ (p - 2)) • (g a a' - g a' a) := by
    simp only [map_mul, map_sub, apply_ite cast, map_one, map_zero, ← smul_smul, sub_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_comm]; simp
  rw [← Finset.sum_add_distrib, Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have ht1 : (∑ c, ∑ c', cast (∑ s, bC s i j a a' * bC s i j c c') • (F i j a a' * F i j c c')) =
      cast (νSq ^ (p - 2)) • (F i j a a' * F i j a a' - F i j a a' * F i j a' a) := by
    simp_rw [show ∀ c c', (∑ s, bC s i j a a' * bC s i j c c') = _ from
      sum_basisAlt_update_two_mul_diag νSq horth hb hgram hij a a']
    exact hd a a' (fun c c' ↦ F i j a a' * F i j c c')
  have ht2 : (∑ c, ∑ c', cast (∑ s, bC s i j a a' * bC s j i c c') • (F i j a a' * F j i c c')) =
      cast (νSq ^ (p - 2)) • (F i j a a' * F j i a' a - F i j a a' * F j i a a') := by
    have hsw c c' : (∑ s, bC s i j a a' * bC s j i c c') = ∑ s, bC s i j a a' * bC s i j c' c :=
      Finset.sum_congr rfl fun _ _ ↦ by dsimp [bC]; rw [Function.update_comm hij.symm]
    simp_rw [hsw, show ∀ c c', (∑ s, bC s i j a a' * bC s i j c' c) = _ from
      fun c c' ↦ sum_basisAlt_update_two_mul_diag νSq horth hb hgram hij a a' c' c]
    rw [Finset.sum_comm]; exact hd a a' (fun c' c ↦ F i j a a' * F j i c c')
  rw [ht1, ht2, ← smul_add]; congr 1; abel

private lemma sum_basisAlt_update_lam_cross_zero {N p m : ℕ} {𝕜 M : Type*} [CommRing 𝕜]
    [AddCommGroup M] [Module 𝕜 M] (cast : ℝ →+* 𝕜) {v lam : Fin p → EuclideanSpace ℝ (Fin N)}
    {b : Fin m → EuclideanSpace ℝ (Fin N)} (horth : ∀ a : Fin m, ∀ j : Fin p, ⟪b a, v j⟫_ℝ = 0)
    (F : Fin p → Fin p → Fin m → Fin m → M) :
    ∑ s : Fin p ↪o Fin N, cast (∑ k : Fin p, basisAlt N p s (Function.update v k (lam k))) •
      ∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i, ∑ a : Fin m, ∑ a' : Fin m,
        cast (basisAlt N p s (Function.update (Function.update v i (b a)) j (b a'))) •
          F i j a a' = 0 := by
  simp_rw [Finset.smul_sum, smul_smul, ← map_mul]
  rw [sum_pull_4 Finset.univ (fun _ ↦ Finset.univ.erase _) Finset.univ (fun _ ↦ Finset.univ)]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
  have hs : (∑ s : Fin p ↪o Fin N, (∑ k : Fin p, basisAlt N p s (Function.update v k (lam k))) *
      basisAlt N p s (Function.update (Function.update v i (b a)) j (b a'))) = 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦ sum_basisAlt_update_mul_update_two_eq_zero
      (fun _ j' ↦ horth a j') (fun _ j' ↦ horth a' j') k (Finset.ne_of_mem_erase hj).symm
  rw [← Finset.sum_smul, ← map_sum, hs, map_zero, zero_smul]

/-! ### 2. Signed `§5.1` `T`-Contraction, Gaussian Integration, and Grassmann Quartic -/

/-- Normalized signed `§5.1` tensor–`λ` contraction (`eq:tensoraction`, `main.tex:600`):
`((p - 1)!)⁻¹ ∑ σ, sign(σ) T(λ(σ 0), v(σ 1), ..., v(σ (p - 1)))`. -/
def tensorLamPairing {N p : ℕ} (hp : 1 ≤ p) (T : AntisymTensor N p)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((p - 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin p),
    (Equiv.Perm.sign σ : ℝ) * T (fun k ↦ if k = ⟨0, hp⟩ then lam (σ ⟨0, hp⟩) else v (σ k))

/-- Unfolding equality for `tensorLamPairing`. -/
theorem tensorLamPairing_def {N p : ℕ} (hp : 1 ≤ p) (T : AntisymTensor N p)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) : tensorLamPairing hp T v lam =
      ((p - 1).factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℝ) *
        T (fun k ↦ if k = ⟨0, hp⟩ then lam (σ ⟨0, hp⟩) else v (σ k)) := by rfl

/-- Reduction of `tensorLamPairing` to `∑ i, T (Function.update v i (lam i))`. -/
theorem tensorLamPairing_eq_sum_update {N p : ℕ} (hp : 1 ≤ p) (T : AntisymTensor N p)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) :
    tensorLamPairing hp T v lam = ∑ i : Fin p, T (Function.update v i (lam i)) := by
  let i₀ : Fin p := ⟨0, hp⟩
  have hterm (σ : Equiv.Perm (Fin p)) : (Equiv.Perm.sign σ : ℝ) * T (fun k ↦ if k = i₀ then
      lam (σ i₀) else v (σ k)) = T (Function.update v (σ i₀) (lam (σ i₀))) := by
    have hfun : (fun k ↦ if k = i₀ then lam (σ i₀) else v (σ k)) =
        Function.update v (σ i₀) (lam (σ i₀)) ∘ σ := by
      ext k a; by_cases hk : k = i₀ <;> simp [hk, σ.injective.ne]
    rw [hfun, T.map_perm]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [tensorLamPairing_def, Finset.sum_congr rfl fun σ _ ↦ hterm σ,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : Equiv.Perm (Fin p) ↦ σ i₀) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib (i : Fin p) : (∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = i,
      T (Function.update v (σ i₀) (lam (σ i₀)))) =
      ((p - 1).factorial : ℝ) * T (Function.update v i (lam i)) := by
    rw [Finset.sum_congr rfl fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
      card_perm_one_eq hp i₀ i, nsmul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

private lemma tensorLamPairing_eq_coord_sum {N p : ℕ} (hp : 1 ≤ p) (T : AntisymTensor N p)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) :
    tensorLamPairing hp T v lam = ∑ s : Fin p ↪o Fin N, antisymTensorCoordEquiv N p T s *
      ∑ i : Fin p, basisAlt N p s (Function.update v i (lam i)) := by
  rw [tensorLamPairing_eq_sum_update]
  have hT := ((antisymTensorCoordEquiv N p).symm_apply_apply T).symm
  rw [antisymTensorCoordEquiv_symm_apply] at hT
  conv_lhs => arg 2; ext i; rw [hT, alternating_finset_sum_apply]
  simp_rw [smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma measurable_tensorLamPairing {N p : ℕ} (hp : 1 ≤ p)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) : @Measurable (AntisymTensor N p) ℝ
      (antisymTensorMeasurableSpace N p) inferInstance (fun T ↦ tensorLamPairing hp T v lam) := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  simp_rw [tensorLamPairing_eq_coord_sum]
  exact Finset.measurable_sum _ fun s _ ↦
    ((measurable_pi_apply s).comp (measurable_antisymTensorCoordEquiv N p)).mul_const _

/-- Integrability of `T ↦ exp (i * tensorLamPairing hp T v lam)` under `tensorGaussianMeasure`. -/
theorem integrable_cexp_I_tensorLamPairing {N p : ℕ} (hp : 1 ≤ p) (α : ℝ)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) : MeasureTheory.Integrable
      (fun T : AntisymTensor N p ↦ Complex.exp (Complex.I * (tensorLamPairing hp T v lam : ℂ)))
      (tensorGaussianMeasure N p α) := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  let _ : IsProbabilityMeasure (tensorGaussianMeasure N p α) :=
    isProbabilityMeasure_tensorGaussianMeasure N p α
  exact Integrable.of_bound
    (Complex.continuous_exp.measurable.comp ((measurable_const (a := Complex.I)).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_tensorLamPairing hp v lam)))).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun T ↦ by rw [Complex.norm_exp]; simp)

/-- Exact Gaussian `T`-integration (`eq:integrated-tensor`, `main.tex:615–620`):
`∫ T, exp(i * tensorLamPairing hp T v lam) dμ =
exp(-(4 α p!)⁻¹ ∑ s, (∑ i, basisAlt s (update v i (lam i)))^2)`. -/
theorem integral_cexp_I_tensorLamPairing {N p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 < α)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) :
    @MeasureTheory.integral (AntisymTensor N p) ℂ _ _ (antisymTensorMeasurableSpace N p)
      (tensorGaussianMeasure N p α)
      (fun T ↦ Complex.exp (Complex.I * (tensorLamPairing hp T v lam : ℂ))) =
      Complex.exp (-(((4 * α * (p.factorial : ℝ))⁻¹ * ∑ s : Fin p ↪o Fin N,
        (∑ i : Fin p, basisAlt N p s (Function.update v i (lam i))) ^ 2 : ℝ) : ℂ)) := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  let w (s : Fin p ↪o Fin N) : ℝ := ∑ i : Fin p, basisAlt N p s (Function.update v i (lam i))
  have hm : AEStronglyMeasurable
      (fun T ↦ Complex.exp (Complex.I * (tensorLamPairing hp T v lam : ℂ)))
      (tensorGaussianMeasure N p α) :=
    (Complex.continuous_exp.measurable.comp ((measurable_const (a := Complex.I)).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_tensorLamPairing hp v lam)))).aestronglyMeasurable
  rw [tensorGaussianMeasure_def] at hm ⊢
  rw [integral_map (measurable_antisymTensorCoordEquiv_symm N p).aemeasurable hm]
  have hfun : (fun c : (Fin p ↪o Fin N) → ℝ ↦ Complex.exp (Complex.I * (tensorLamPairing hp
      ((antisymTensorCoordEquiv N p).symm c) v lam : ℂ))) = fun c ↦ ∏ s : Fin p ↪o Fin N,
      Complex.exp ((Complex.I * (w s : ℂ)) * (c s : ℂ)) := funext fun c ↦ by
    rw [tensorLamPairing_eq_coord_sum]; simp only [LinearEquiv.apply_symm_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun s _ ↦ ?_; rw [← Complex.exp_sum]; refine congrArg _ ?_
    dsimp only [w]; rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, tensorGaussianLaw_def, integral_fintype_prod_eq_prod
    (fun s (x : ℝ) ↦ Complex.exp ((Complex.I * (w s : ℂ)) * (x : ℂ)))]
  have hmgf s : (∫ x : ℝ, Complex.exp ((Complex.I * (w s : ℂ)) * (x : ℂ)) ∂gaussianReal 0
      (Real.toNNReal (2 * α * (p.factorial : ℝ))⁻¹)) = Complex.exp (-(((Real.toNNReal
      (2 * α * (p.factorial : ℝ))⁻¹ : ℝ) / 2 * w s ^ 2 : ℝ) : ℂ)) := by
    change complexMGF id (gaussianReal 0 _) (Complex.I * (w s : ℂ)) = _
    rw [complexMGF_id_gaussianReal]; refine congrArg Complex.exp ?_
    rw [Complex.ofReal_zero, mul_zero, zero_add, mul_pow, Complex.I_sq]; push_cast; ring
  simp_rw [hmgf, ← Complex.exp_sum, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum]
  refine congrArg Complex.exp ?_
  have hv : ((Real.toNNReal (2 * α * (p.factorial : ℝ))⁻¹ : ℝ) / 2) =
      (4 * α * (p.factorial : ℝ))⁻¹ := by
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp [hα.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)]; norm_num
  rw [hv]

/-- The Levi-Civita quadratic `λ`-form `tensorLamQuad` (`eq:int-tensor-full-expr`,
`main.tex:635–636`) for `2 ≤ p`. -/
def tensorLamQuad {N p : ℕ} (hp : 2 ≤ p) (v lam : Fin p → EuclideanSpace ℝ (Fin N)) : ℝ :=
  let i₀ : Fin p := ⟨0, by omega⟩; let i₁ : Fin p := ⟨1, hp⟩
  ((p - 1).factorial : ℝ)⁻¹ * ∑ σ₁ : Equiv.Perm (Fin p), ∑ σ₂ : Equiv.Perm (Fin p),
    (Equiv.Perm.sign σ₁ : ℝ) * (Equiv.Perm.sign σ₂ : ℝ) * (⟪lam (σ₁ i₀), lam (σ₂ i₀)⟫_ℝ *
      ∏ k ∈ (Finset.univ : Finset (Fin p)).erase i₀, ⟪v (σ₁ k), v (σ₂ k)⟫_ℝ + ((p : ℝ) - 1) *
      ⟪lam (σ₁ i₀), v (σ₂ i₀)⟫_ℝ * ⟪v (σ₁ i₁), lam (σ₂ i₁)⟫_ℝ *
      ∏ k ∈ ((Finset.univ : Finset (Fin p)).erase i₀).erase i₁, ⟪v (σ₁ k), v (σ₂ k)⟫_ℝ)

/-- Unfolding equality for `tensorLamQuad`. -/
theorem tensorLamQuad_def {N p : ℕ} (hp : 2 ≤ p) (v lam : Fin p → EuclideanSpace ℝ (Fin N)) :
    tensorLamQuad hp v lam = let i₀ : Fin p := ⟨0, by omega⟩; let i₁ : Fin p := ⟨1, hp⟩
      ((p - 1).factorial : ℝ)⁻¹ * ∑ σ₁ : Equiv.Perm (Fin p), ∑ σ₂ : Equiv.Perm (Fin p),
        (Equiv.Perm.sign σ₁ : ℝ) * (Equiv.Perm.sign σ₂ : ℝ) * (⟪lam (σ₁ i₀), lam (σ₂ i₀)⟫_ℝ *
          ∏ k ∈ (Finset.univ : Finset (Fin p)).erase i₀, ⟪v (σ₁ k), v (σ₂ k)⟫_ℝ + ((p : ℝ) - 1) *
          ⟪lam (σ₁ i₀), v (σ₂ i₀)⟫_ℝ * ⟪v (σ₁ i₁), lam (σ₂ i₁)⟫_ℝ *
          ∏ k ∈ ((Finset.univ : Finset (Fin p)).erase i₀).erase i₁,
            ⟪v (σ₁ k), v (σ₂ k)⟫_ℝ) := by rfl

private lemma perm_update_split {N p : ℕ} (v lam : Fin p → EuclideanSpace ℝ (Fin N))
    (π : Equiv.Perm (Fin p)) :
    (∑ i : Fin p, ∑ j : Fin p,
      ∏ k : Fin p, ⟪Function.update v i (lam i) k, Function.update v j (lam j) (π k)⟫_ℝ) =
      (∑ i : Fin p, ⟪lam i, lam (π i)⟫_ℝ * ∏ k ∈ Finset.univ.erase i, ⟪v k, v (π k)⟫_ℝ) +
        ∑ i : Fin p, ∑ m ∈ Finset.univ.erase i, ⟪lam i, v (π i)⟫_ℝ * ⟪v m, lam (π m)⟫_ℝ *
          ∏ k ∈ (Finset.univ.erase i).erase m, ⟪v k, v (π k)⟫_ℝ := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (π i))]; congr 1
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
      have hki := Finset.ne_of_mem_erase hk
      rw [Function.update_of_ne hki, Function.update_of_ne (π.injective.ne hki)])
  · refine Finset.sum_bij (fun j _ ↦ π.symm j) (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.ne_of_mem_erase hj (by simp [← h]), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ π.symm.injective h) (fun m hm ↦ ⟨π m, Finset.mem_erase.mpr
        ⟨π.injective.ne (Finset.ne_of_mem_erase hm), Finset.mem_univ _⟩, by simp⟩) (fun j hj ↦ ?_)
    have hjne := Finset.ne_of_mem_erase hj
    have hmne : π.symm j ≠ i := fun h ↦ hjne (by rw [← h, Equiv.apply_symm_apply])
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase
      (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hmne, Finset.mem_univ _⟩),
      Function.update_self, Function.update_of_ne hjne.symm, Function.update_of_ne hmne,
      Equiv.apply_symm_apply, Function.update_self, ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
      have hk2 := Finset.mem_erase.mp hk; have hk1 := Finset.mem_erase.mp hk2.2
      rw [Function.update_of_ne hk1.1,
        Function.update_of_ne (fun h ↦ hk2.1 (((Equiv.symm_apply_eq π).mpr h.symm).symm))])

private lemma tensorLamQuad_eq_perm_sum {N p : ℕ} (hp : 2 ≤ p)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) :
    tensorLamQuad hp v lam = ∑ π : Equiv.Perm (Fin p), (Equiv.Perm.sign π : ℝ) *
      ((∑ i : Fin p, ⟪lam i, lam (π i)⟫_ℝ * ∏ k ∈ Finset.univ.erase i, ⟪v k, v (π k)⟫_ℝ) +
        ∑ i : Fin p, ∑ m ∈ Finset.univ.erase i, ⟪lam i, v (π i)⟫_ℝ * ⟪v m, lam (π m)⟫_ℝ *
          ∏ k ∈ (Finset.univ.erase i).erase m, ⟪v k, v (π k)⟫_ℝ) := by
  let i₀ : Fin p := ⟨0, by omega⟩; let i₁ : Fin p := ⟨1, hp⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hfac1 : ((p - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let f0 (π : Equiv.Perm (Fin p)) (i : Fin p) :=
    ⟪lam i, lam (π i)⟫_ℝ * ∏ k ∈ Finset.univ.erase i, ⟪v k, v (π k)⟫_ℝ
  let f1 (π : Equiv.Perm (Fin p)) (i m : Fin p) :=
    ⟪lam i, v (π i)⟫_ℝ * ⟪v m, lam (π m)⟫_ℝ * ∏ k ∈ (Finset.univ.erase i).erase m, ⟪v k, v (π k)⟫_ℝ
  rw [tensorLamQuad_def]; dsimp only
  have hreidx (σ₁ : Equiv.Perm (Fin p)) : (∑ σ₂ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ₁ : ℝ) *
      (Equiv.Perm.sign σ₂ : ℝ) * (⟪lam (σ₁ ⟨0, by omega⟩), lam (σ₂ ⟨0, by omega⟩)⟫_ℝ *
      ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, ⟪v (σ₁ k), v (σ₂ k)⟫_ℝ + ((p : ℝ) - 1) *
      ⟪lam (σ₁ ⟨0, by omega⟩), v (σ₂ ⟨0, by omega⟩)⟫_ℝ *
      ⟪v (σ₁ ⟨1, hp⟩), lam (σ₂ ⟨1, hp⟩)⟫_ℝ *
      ∏ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, hp⟩,
      ⟪v (σ₁ k), v (σ₂ k)⟫_ℝ)) = ∑ π : Equiv.Perm (Fin p), (Equiv.Perm.sign π : ℝ) *
      (f0 π (σ₁ i₀) + ((p : ℝ) - 1) * f1 π (σ₁ i₀) (σ₁ i₁)) := by
    refine (Equiv.sum_comp (Equiv.mulRight σ₁) _).symm.trans (Finset.sum_congr rfl fun π _ ↦ ?_)
    have hs : (Equiv.Perm.sign σ₁ : ℝ) * (Equiv.Perm.sign (π * σ₁) : ℝ) =
        (Equiv.Perm.sign π : ℝ) := by
      rw [map_mul, Units.val_mul, Int.cast_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h | h <;> simp [h, mul_comm]
    have hg1 : (Finset.univ.erase i₀).image σ₁ = Finset.univ.erase (σ₁ i₀) := by
      rw [Finset.image_erase σ₁.injective, Finset.image_univ_of_surjective σ₁.surjective]
    have hg2 : ((Finset.univ.erase i₀).erase i₁).image σ₁ =
        (Finset.univ.erase (σ₁ i₀)).erase (σ₁ i₁) := by rw [Finset.image_erase σ₁.injective, hg1]
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply]
    dsimp only [f0, f1]
    rw [← hg2, Finset.prod_image (fun _ _ _ _ h ↦ σ₁.injective h), ← hg1,
      Finset.prod_image (fun _ _ _ _ h ↦ σ₁.injective h), hs]
    dsimp only [i₀, i₁]; ring
  simp_rw [hreidx]; rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp_rw [mul_add, Finset.sum_add_distrib]; rw [mul_add]; congr 1
  · have h1 : (∑ σ₁ : Equiv.Perm (Fin p), (Equiv.Perm.sign π : ℝ) * f0 π (σ₁ i₀)) =
        ((p - 1).factorial : ℝ) * ((Equiv.Perm.sign π : ℝ) * ∑ i, f0 π i) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun σ₁ : Equiv.Perm (Fin p) ↦ σ₁ i₀) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib (i : Fin p) : (∑ σ₁ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = i,
          (Equiv.Perm.sign π : ℝ) * f0 π (σ₁ i₀)) =
          ((p - 1).factorial : ℝ) * ((Equiv.Perm.sign π : ℝ) * f0 π i) := by
        rw [Finset.sum_congr rfl fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
          card_perm_one_eq (by omega) i₀ i, nsmul_eq_mul]
      simp_rw [hfib, ← Finset.mul_sum]
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hfac1, one_mul]
  · have h2 : (∑ σ₁ : Equiv.Perm (Fin p), (Equiv.Perm.sign π : ℝ) * (((p : ℝ) - 1) *
        f1 π (σ₁ i₀) (σ₁ i₁))) = ((p - 1).factorial : ℝ) * ((Equiv.Perm.sign π : ℝ) *
        ∑ i, ∑ m ∈ Finset.univ.erase i, f1 π i m) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin p)).offDiag)
        (g := fun σ₁ : Equiv.Perm (Fin p) ↦ (σ₁ i₀, σ₁ i₁)) (fun σ₁ _ ↦ Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, σ₁.injective.ne hi01⟩)]
      have hfib q (hq : q ∈ (Finset.univ : Finset (Fin p)).offDiag) :
          (∑ σ₁ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦ (σ i₀, σ i₁) = q),
            (Equiv.Perm.sign π : ℝ) * (((p : ℝ) - 1) * f1 π (σ₁ i₀) (σ₁ i₁))) =
            ((p - 1).factorial : ℝ) * ((Equiv.Perm.sign π : ℝ) * f1 π q.1 q.2) := by
        rw [Finset.sum_congr rfl fun _ hσ ↦ by
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Finset.mem_filter.mp hσ).2
          dsimp only at h1 h2; rw [h1, h2],
          Finset.sum_const, nsmul_eq_mul, show (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦
            (σ i₀, σ i₁) = q) = Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ i₀ = q.1 ∧
            σ i₁ = q.2 from by ext σ; simp [Prod.ext_iff],
          card_perm_apply_two_eq hp hi01 (Finset.mem_offDiag.mp hq).2.2]
        have hfac : ((p - 1).factorial : ℝ) = ((p : ℝ) - 1) * ((p - 2).factorial : ℝ) := by
          rw [show p - 1 = (p - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_sub hp]; push_cast; ring
        rw [hfac]; ring
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, ← Finset.mul_sum]; congr 2
      rw [show (Finset.univ : Finset (Fin p)).offDiag = Finset.univ.filter
          (fun q : Fin p × Fin p ↦ q.1 ≠ q.2) from by ext ⟨_, _⟩; simp [Finset.mem_offDiag],
        Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_filter, Finset.filter_ne]
    rw [h2, ← mul_assoc, inv_mul_cancel₀ hfac1, one_mul]

/-- Exact equality between the Cauchy–Binet sum of squares of `basisAlt` updates and
`tensorLamQuad` (`eq:int-tensor-full-expr`, `main.tex:635–636`). -/
theorem sum_update_sq_eq_tensorLamQuad {N p : ℕ} (hp : 2 ≤ p)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) :
    ∑ s : Fin p ↪o Fin N, (∑ i : Fin p, basisAlt N p s (Function.update v i (lam i))) ^ 2 =
      tensorLamQuad hp v lam := by
  rw [tensorLamQuad_eq_perm_sum hp v lam]
  have h1 : (∑ s : Fin p ↪o Fin N,
        (∑ i : Fin p, basisAlt N p s (Function.update v i (lam i))) ^ 2) =
      ∑ i, ∑ j, ∑ s : Fin p ↪o Fin N, basisAlt N p s (Function.update v i (lam i)) *
        basisAlt N p s (Function.update v j (lam j)) := by
    simp_rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h2 i j : (∑ s : Fin p ↪o Fin N, basisAlt N p s (Function.update v i (lam i)) *
        basisAlt N p s (Function.update v j (lam j))) = ∑ π : Equiv.Perm (Fin p),
      (Equiv.Perm.sign π : ℝ) * ∏ k : Fin p,
        ⟪Function.update v i (lam i) k, Function.update v j (lam j) (π k)⟫_ℝ := by
    rw [sum_basisAlt_mul, ← Matrix.det_transpose, Matrix.det_apply']
    exact Finset.sum_congr rfl fun π _ ↦ by simp
  simp_rw [h1, h2, ← perm_update_split v lam]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- `tensorLamQuad` rewrite of `integral_cexp_I_tensorLamPairing` (`eq:int-tensor-full-expr`,
`main.tex:635–636`). -/
theorem integral_cexp_I_tensorLamPairing_eq_tensorLamQuad {N p : ℕ} (hp : 2 ≤ p) {α : ℝ}
    (hα : 0 < α) (v lam : Fin p → EuclideanSpace ℝ (Fin N)) :
    @MeasureTheory.integral (AntisymTensor N p) ℂ _ _ (antisymTensorMeasurableSpace N p)
      (tensorGaussianMeasure N p α)
      (fun T ↦ Complex.exp (Complex.I * (tensorLamPairing (by omega : 1 ≤ p) T v lam : ℂ))) =
      Complex.exp (-(((4 * α * (p.factorial : ℝ))⁻¹ * tensorLamQuad hp v lam : ℝ) : ℂ)) := by
  rw [integral_cexp_I_tensorLamPairing (by omega : 1 ≤ p) hα v lam, sum_update_sq_eq_tensorLamQuad]

private lemma sum_ext4_collapse {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {m : ℕ}
    (x₁ y₁ x₂ y₂ : Fin m → V) : (∑ a : Fin m, ∑ a' : Fin m,
      ((ExteriorAlgebra.ι R (x₁ a) * ExteriorAlgebra.ι R (y₁ a')) *
          (ExteriorAlgebra.ι R (x₁ a) * ExteriorAlgebra.ι R (y₁ a')) -
        (ExteriorAlgebra.ι R (x₁ a) * ExteriorAlgebra.ι R (y₁ a')) *
          (ExteriorAlgebra.ι R (x₁ a') * ExteriorAlgebra.ι R (y₁ a)) +
        (ExteriorAlgebra.ι R (x₁ a) * ExteriorAlgebra.ι R (y₁ a')) *
          (ExteriorAlgebra.ι R (x₂ a') * ExteriorAlgebra.ι R (y₂ a)) -
        (ExteriorAlgebra.ι R (x₁ a) * ExteriorAlgebra.ι R (y₁ a')) *
          (ExteriorAlgebra.ι R (x₂ a) * ExteriorAlgebra.ι R (y₂ a')))) =
      -((∑ a, ExteriorAlgebra.ι R (x₁ a) * ExteriorAlgebra.ι R (x₂ a)) *
          (∑ a, ExteriorAlgebra.ι R (y₂ a) * ExteriorAlgebra.ι R (y₁ a)) +
        (∑ a, ExteriorAlgebra.ι R (x₁ a) * ExteriorAlgebra.ι R (y₂ a)) *
          (∑ a, ExteriorAlgebra.ι R (x₂ a) * ExteriorAlgebra.ι R (y₁ a)) -
        (∑ a, ExteriorAlgebra.ι R (x₁ a) * ExteriorAlgebra.ι R (y₁ a)) *
          (∑ a, ExteriorAlgebra.ι R (x₁ a) * ExteriorAlgebra.ι R (y₁ a))) := by
  let ι : V →ₗ[R] ExteriorAlgebra R V := ExteriorAlgebra.ι R
  have hswap (x y : V) : ι x * ι y = -(ι y * ι x) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) x y)
  have hsq (x : V) : ι x * ι x = 0 := ExteriorAlgebra.ι_sq_zero x
  have hmid (a b c d : V) : (ι a * ι b) * (ι c * ι d) = -((ι a * ι c) * (ι b * ι d)) := by
    rw [mul_assoc (ι a), ← mul_assoc (ι b), hswap b c]; simp only [neg_mul, mul_neg, mul_assoc]
  have hflip (a b c d : V) : (ι a * ι b) * (ι c * ι d) = -((ι a * ι d) * (ι c * ι b)) := by
    rw [hswap c d, mul_neg, hmid, neg_neg, hswap b c, mul_neg, mul_assoc]
  have hmc (a b c d : V) : (ι a * ι b) * (ι c * ι d) = (ι a * ι c) * (ι d * ι b) := by
    rw [hmid, hswap b d, mul_neg, neg_neg]
  have hpt (a a' : Fin m) : ((ι (x₁ a) * ι (y₁ a')) * (ι (x₁ a) * ι (y₁ a')) -
      (ι (x₁ a) * ι (y₁ a')) * (ι (x₁ a') * ι (y₁ a)) +
      (ι (x₁ a) * ι (y₁ a')) * (ι (x₂ a') * ι (y₂ a)) -
      (ι (x₁ a) * ι (y₁ a')) * (ι (x₂ a) * ι (y₂ a'))) =
      -((ι (x₁ a) * ι (x₂ a)) * (ι (y₂ a') * ι (y₁ a')) +
        (ι (x₁ a) * ι (y₂ a)) * (ι (x₂ a') * ι (y₁ a')) -
        (ι (x₁ a) * ι (y₁ a)) * (ι (x₁ a') * ι (y₁ a'))) := by
    rw [hmid (x₁ a) (y₁ a'), hsq (x₁ a), zero_mul, neg_zero, hflip (x₁ a) (y₁ a'),
      hflip (x₁ a) (y₁ a'), hmc (x₁ a) (y₁ a')]; abel
  dsimp only [ι] at hpt
  simp_rw [hpt, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]

/-- Grassmann `T`-coupling `Φ_s` of transverse fermions `ψ̄^⊥, ψ^⊥` to basis form `basisAlt N p s`
(`eq:tensoraction`, `main.tex:600, 611`). -/
def transFermiTensorCoupling {N p m : ℕ} (s : Fin p ↪o Fin N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N)) :
    ExteriorAlgebra ℝ (Fin (2 * p * m) → ℝ) :=
  ∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i, ∑ a : Fin m, ∑ a' : Fin m,
    basisAlt N p s (Function.update (Function.update v i (b a)) j (b a')) •
      (ExteriorAlgebra.ι ℝ (Pi.single ⟨2 * (a.1 * p + i.1),
          by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
        ExteriorAlgebra.ι ℝ (Pi.single ⟨2 * (a'.1 * p + j.1) + 1,
          by rw [Nat.mul_assoc]; nlinarith [a'.2, j.2]⟩ 1))

/-- Unfolding equality for `transFermiTensorCoupling`. -/
theorem transFermiTensorCoupling_def {N p m : ℕ} (s : Fin p ↪o Fin N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N)) :
    transFermiTensorCoupling s v b = ∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
      ∑ a : Fin m, ∑ a' : Fin m, basisAlt N p s (Function.update (Function.update v i (b a)) j
        (b a')) • (ExteriorAlgebra.ι ℝ (Pi.single ⟨2 * (a.1 * p + i.1),
          by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
        ExteriorAlgebra.ι ℝ (Pi.single ⟨2 * (a'.1 * p + j.1) + 1,
          by rw [Nat.mul_assoc]; nlinarith [a'.2, j.2]⟩ 1)) := by rfl

/-- `T`-averaged Grassmann quartic interaction `(4 α p!)⁻¹ ∑ s, (transFermiTensorCoupling s v b)^2`
(`eq:integrated-tensor`, `eq:int-tensor-full-expr`). -/
def transFermiQuarticAvg {N p m : ℕ} (α : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N)) :
    ExteriorAlgebra ℝ (Fin (2 * p * m) → ℝ) :=
  (4 * α * (p.factorial : ℝ))⁻¹ • ∑ s : Fin p ↪o Fin N, transFermiTensorCoupling s v b ^ 2

/-- Unfolding equality for `transFermiQuarticAvg`. -/
theorem transFermiQuarticAvg_def {N p m : ℕ} (α : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N)) :
    transFermiQuarticAvg α v b = (4 * α * (p.factorial : ℝ))⁻¹ •
      ∑ s : Fin p ↪o Fin N, transFermiTensorCoupling s v b ^ 2 := by rfl

/-- Vanishing of the `λ`–`(ψ̄^⊥, ψ^⊥)` cross term in `eq:tensor-averaging-with-par-perp`
(`main.tex:627`) when `b` is orthogonal to `v`. -/
theorem sum_transFermiTensorCoupling_lam_cross_eq_zero {N p m : ℕ}
    {v lam : Fin p → EuclideanSpace ℝ (Fin N)} {b : Fin m → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ a : Fin m, ∀ j : Fin p, ⟪b a, v j⟫_ℝ = 0) : ∑ s : Fin p ↪o Fin N,
      (∑ k : Fin p, basisAlt N p s (Function.update v k (lam k))) •
        transFermiTensorCoupling s v b = 0 := by
  simp_rw [transFermiTensorCoupling_def]; exact sum_basisAlt_update_lam_cross_zero (.id ℝ) horth _

/-- Under transverse orthonormality `b ⊥ v` and `gramMatrix v = νSq • 1`, the `T`-averaged
Grassmann quartic matches `transFourFermiAction p m (νSq ^ (p - 2) / (4 * α * p!))`
(`eq:int-tensor-full-expr`, `eq:spsi-final-fourfermi`, `main.tex:633–634, 919–920`). -/
theorem sum_bfDot_add_transFermiQuarticAvg_eq {N p m : ℕ} (α νSq : ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} {b : Fin m → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ a : Fin m, ∀ j : Fin p, ⟪b a, v j⟫_ℝ = 0) (hb : Orthonormal ℝ b)
    (hgram : gramMatrix v = νSq • 1) :
    (∑ i : Fin p, bfDot (R := ℝ) p m i i) + transFermiQuarticAvg α v b =
      transFourFermiAction p m (νSq ^ (p - 2) / (4 * α * (p.factorial : ℝ))) := by
  let xB (i : Fin p) (a : Fin m) : Fin (2 * p * m) → ℝ :=
    Pi.single ⟨2 * (a.1 * p + i.1), by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1
  let xF (i : Fin p) (a : Fin m) : Fin (2 * p * m) → ℝ :=
    Pi.single ⟨2 * (a.1 * p + i.1) + 1, by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1
  have hsq : ∑ s : Fin p ↪o Fin N, transFermiTensorCoupling s v b ^ 2 = (-(νSq ^ (p - 2))) •
      ∑ i : Fin p, ∑ j : Fin p, (bbDot p m i j * ffDot p m i j +
        bfDot p m i i * bfDot p m j j - bfDot p m i j * bfDot p m i j) := by
    have hdiag (i : Fin p) : (bbDot (R := ℝ) p m i i * ffDot p m i i +
        bfDot p m i i * bfDot p m i i - bfDot p m i i * bfDot p m i i) = 0 := by
      have hbb : bbDot (R := ℝ) p m i i = 0 := by
        rw [bbDot_def]; exact Finset.sum_eq_zero fun _ _ ↦ ExteriorAlgebra.ι_sq_zero _
      rw [hbb, zero_mul]; abel
    rw [show (∑ s : Fin p ↪o Fin N, transFermiTensorCoupling s v b ^ 2) =
        ∑ s : Fin p ↪o Fin N, (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m,
          (RingHom.id ℝ) (basisAlt N p s (Function.update (Function.update v i (b a)) j (b a'))) •
            (ExteriorAlgebra.ι ℝ (xB i a) * ExteriorAlgebra.ι ℝ (xF j a'))) ^ 2 from rfl,
      sum_basisAlt_quad_collapse (RingHom.id ℝ) νSq horth hb hgram]
    simp only [RingHom.id_apply]
    simp_rw [fun i j ↦ sum_ext4_collapse (R := ℝ) (xB i) (xF j) (xB j) (xF i),
      Finset.sum_neg_distrib]
    rw [smul_neg, ← neg_smul]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [bbDot_def, ffDot_def, bfDot_def, xB, xF]
  rw [transFermiQuarticAvg_def, hsq, transFourFermiAction_def, smul_smul, mul_neg, neg_smul,
    ← sub_eq_add_neg, div_eq_mul_inv, mul_comm (νSq ^ (p - 2))]

/-! ### 3. Genuine `§8.2` & Appendix D Splitting (`eq:pjp`, `eq:nst`, `eq:nsnot`) -/

/-- Superfield pairing `Ψ₁ · J(T, v) · Ψ₂` in `GenuineSuperAlg M` induced by `jacOp T v`. -/
def superFieldJacOp {M N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (Ψ₁ Ψ₂ : Fin p → Fin N → GenuineSuperAlg M) :
    GenuineSuperAlg M :=
  ∑ i₁ : Fin p, ∑ a₁ : Fin N, ∑ i₂ : Fin p, ∑ a₂ : Fin N,
    ((jacOp T v (Pi.single i₂ (EuclideanSpace.single a₂ 1)) i₁ a₁ : ℝ) : ℂ) •
      (Ψ₁ i₁ a₁ * Ψ₂ i₂ a₂)

/-- Unfolding equality for `superFieldJacOp`. -/
theorem superFieldJacOp_def {M N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (Ψ₁ Ψ₂ : Fin p → Fin N → GenuineSuperAlg M) :
    superFieldJacOp T v Ψ₁ Ψ₂ = ∑ i₁ : Fin p, ∑ a₁ : Fin N, ∑ i₂ : Fin p, ∑ a₂ : Fin N,
      ((jacOp T v (Pi.single i₂ (EuclideanSpace.single a₂ 1)) i₁ a₁ : ℝ) : ℂ) •
        (Ψ₁ i₁ a₁ * Ψ₂ i₂ a₂) := by rfl

/-- Parallel expansion `Ψ^∥_i = ∑ j, v^j ⊗ A_{i,j}` in `GenuineSuperAlg M` (`main.tex:1451`). -/
def superParExpand {M N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (A : Fin p → Fin p → GenuineSuperAlg M) : Fin p → Fin N → GenuineSuperAlg M :=
  fun i a ↦ ∑ j : Fin p, (v j a : ℂ) • A i j

/-- Unfolding equality for `superParExpand`. -/
theorem superParExpand_def {M N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (A : Fin p → Fin p → GenuineSuperAlg M) :
    superParExpand v A = fun i a ↦ ∑ j : Fin p, (v j a : ℂ) • A i j := by rfl

/-- Parallel coordinates `Ψ^{i j} = ∑ k, g⁻¹_{j k} (v^k · Ψ^i)` in `GenuineSuperAlg M`. -/
def superParCoords {M N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Ψ : Fin p → Fin N → GenuineSuperAlg M) : Fin p → Fin p → GenuineSuperAlg M :=
  fun i j ↦ ∑ k : Fin p, ((gramMatrix v)⁻¹ j k : ℂ) • ∑ a : Fin N, (v k a : ℂ) • Ψ i a

/-- Unfolding equality for `superParCoords`. -/
theorem superParCoords_def {M N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Ψ : Fin p → Fin N → GenuineSuperAlg M) : superParCoords v Ψ = fun i j ↦
      ∑ k : Fin p, ((gramMatrix v)⁻¹ j k : ℂ) • ∑ a : Fin N, (v k a : ℂ) • Ψ i a := by rfl

/-- Transverse projection `Ψ^⊥ = Ψ - Ψ^∥` in `GenuineSuperAlg M` (`main.tex:1446`). -/
def superPerpPart {M N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Ψ : Fin p → Fin N → GenuineSuperAlg M) : Fin p → Fin N → GenuineSuperAlg M :=
  fun i a ↦ Ψ i a - superParExpand v (superParCoords v Ψ) i a

/-- Unfolding equality for `superPerpPart`. -/
theorem superPerpPart_def {M N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Ψ : Fin p → Fin N → GenuineSuperAlg M) :
    superPerpPart v Ψ = fun i a ↦ Ψ i a - superParExpand v (superParCoords v Ψ) i a := by rfl

/-- Exact decomposition `Ψ^∥ + Ψ^⊥ = Ψ` (`main.tex:1446`). -/
theorem superParExpand_add_superPerpPart {M N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Ψ : Fin p → Fin N → GenuineSuperAlg M) :
    superParExpand v (superParCoords v Ψ) + superPerpPart v Ψ = Ψ := by
  ext i a; exact add_sub_cancel _ _

private lemma gram_mul_inv_entry {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) (j k : Fin p) :
    ∑ l : Fin p, ⟪v j, v l⟫_ℝ * (gramMatrix v)⁻¹ l k = if j = k then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, gramMatrix_apply] using congrArg
    (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M j k) (Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix_of_linearIndependent hv)))

/-- Orthogonality of `superPerpPart v Ψ` against all `v j` under `LinearIndependent ℝ v`
(`main.tex:1450`). -/
theorem inner_superPerpPart_eq_zero {M N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) (Ψ : Fin p → Fin N → GenuineSuperAlg M) (i j : Fin p) :
    ∑ a : Fin N, (v j a : ℂ) • superPerpPart v Ψ i a = 0 := by
  have hpar : (∑ a : Fin N, (v j a : ℂ) • superParExpand v (superParCoords v Ψ) i a) =
      ∑ a : Fin N, (v j a : ℂ) • Ψ i a := by
    simp only [superParExpand_def, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    have hgr l : (∑ a : Fin N, ((v j a : ℂ) * (v l a : ℂ)) • superParCoords v Ψ i l) =
        (⟪v j, v l⟫_ℝ : ℂ) • superParCoords v Ψ i l := by
      rw [← Finset.sum_smul]; congr 1; simp [PiLp.inner_apply, mul_comm]
    have hpar2 (l : Fin p) : (⟪v j, v l⟫_ℝ : ℂ) • superParCoords v Ψ i l =
        ∑ k : Fin p, ((⟪v j, v l⟫_ℝ : ℂ) * ((gramMatrix v)⁻¹ l k : ℂ)) •
          ∑ a : Fin N, (v k a : ℂ) • Ψ i a := by
      rw [superParCoords_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    have hinv (k : Fin p) : (∑ l : Fin p, ((⟪v j, v l⟫_ℝ : ℂ) * ((gramMatrix v)⁻¹ l k : ℂ)) •
        ∑ a : Fin N, (v k a : ℂ) • Ψ i a) =
        (if j = k then (1 : ℂ) else 0) • ∑ a : Fin N, (v k a : ℂ) • Ψ i a := by
      rw [← Finset.sum_smul]; congr 1; simpa [Complex.ofReal_sum, Complex.ofReal_mul,
        apply_ite Complex.ofReal] using congrArg Complex.ofReal (gram_mul_inv_entry hv j k)
    rw [Finset.sum_congr rfl fun l _ ↦ hgr l, Finset.sum_congr rfl fun l _ ↦ hpar2 l,
      Finset.sum_comm, Finset.sum_congr rfl fun k _ ↦ hinv k]; simp
  simp_rw [superPerpPart_def, smul_sub, Finset.sum_sub_distrib, hpar, sub_self]

private lemma superFieldJacOp_sum_left {M N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) {ι : Type*} [Fintype ι]
    (X : ι → Fin p → Fin N → GenuineSuperAlg M) (Y : Fin p → Fin N → GenuineSuperAlg M) :
    superFieldJacOp T v (fun i a ↦ ∑ x : ι, X x i a) Y = ∑ x : ι, superFieldJacOp T v (X x) Y := by
  simp_rw [superFieldJacOp_def, Finset.sum_mul, Finset.smul_sum]
  exact (sum_pull_4 Finset.univ (fun _ ↦ Finset.univ) Finset.univ (fun _ ↦ Finset.univ) _).symm

private lemma superFieldJacOp_sum_right {M N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) {ι : Type*} [Fintype ι]
    (X : Fin p → Fin N → GenuineSuperAlg M) (Y : ι → Fin p → Fin N → GenuineSuperAlg M) :
    superFieldJacOp T v X (fun i a ↦ ∑ y : ι, Y y i a) = ∑ y : ι, superFieldJacOp T v X (Y y) := by
  simp_rw [superFieldJacOp_def, Finset.mul_sum, Finset.smul_sum]
  exact (sum_pull_4 Finset.univ (fun _ ↦ Finset.univ) Finset.univ (fun _ ↦ Finset.univ) _).symm

private lemma superFieldJacOp_smul_smul {M N p : ℕ} (T : AntisymTensor N p)
    (v u w : Fin p → EuclideanSpace ℝ (Fin N)) (A B : GenuineSuperAlg M) :
    superFieldJacOp T v (fun i a ↦ (u i a : ℂ) • A) (fun i a ↦ (w i a : ℂ) • B) =
      ((∑ k : Fin p, ⟪u k, jacOp T v w k⟫_ℝ : ℝ) : ℂ) • (A * B) := by
  have hw : w = ∑ i₂ : Fin p, ∑ a₂ : Fin N,
      w i₂ a₂ • (Pi.single i₂ (EuclideanSpace.single a₂ (1 : ℝ))) := by
    ext k b; simp [Finset.sum_apply, Pi.single_apply]
  have hexp : (∑ k : Fin p, ⟪u k, jacOp T v w k⟫_ℝ) = ∑ i₁ : Fin p, ∑ a₁ : Fin N,
      ∑ i₂ : Fin p, ∑ a₂ : Fin N, jacOp T v (Pi.single i₂ (EuclideanSpace.single a₂ 1)) i₁ a₁ *
        (u i₁ a₁ * w i₂ a₂) := by
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, inner_sum, real_inner_smul_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [superFieldJacOp_def, smul_mul_smul_comm, smul_smul, ← Finset.sum_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← hexp]

private lemma superParExpand_eq_sum {M N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (C : Fin p → Fin p → GenuineSuperAlg M) : superParExpand v C = fun i a ↦
      ∑ q : Fin p × Fin p, (parExpand v (Matrix.of (Pi.single q.1 (Pi.single q.2 1))) i a : ℂ) •
        C q.1 q.2 := by
  ext i a; simp only [superParExpand_def, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun _ _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm])
    (by simp)]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma orth_eq_sum_perpProjector {M N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    {W : Fin p → Fin N → GenuineSuperAlg M}
    (hw : ∀ i j : Fin p, ∑ a : Fin N, (v j a : ℂ) • W i a = 0) :
    W = fun i a ↦ ∑ q : Fin p × Fin N, ((Pi.single q.1 (perpProjector v
      (EuclideanSpace.single q.2 1)) : Fin p → _) i a : ℂ) • W q.1 q.2 := by
  ext i a; simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun _ _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm])
    (by simp)]
  simp only [Pi.single_eq_same, perpProjector_apply, PiLp.sub_apply, parProjector_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib]
  have h1 : (∑ b : Fin N, ((EuclideanSpace.single b (1 : ℝ)) a : ℂ) • W i b) = W i a := by simp
  have h2 : (∑ b : Fin N, ((∑ i' : Fin p, ∑ j' : Fin p, ((gramMatrix v)⁻¹ i' j' *
      ⟪v j', EuclideanSpace.single b 1⟫_ℝ) * v i' a : ℝ) : ℂ) • W i b) = 0 := by
    simp_rw [Complex.ofReal_sum, Finset.sum_smul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i' _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hsm b : (((gramMatrix v)⁻¹ i' j' * ⟪v j', EuclideanSpace.single b 1⟫_ℝ * v i' a : ℝ) :
        ℂ) • W i b = (((gramMatrix v)⁻¹ i' j' : ℂ) * (v i' a : ℂ)) • ((v j' b : ℂ) • W i b) := by
      have hin : ⟪v j', EuclideanSpace.single b (1 : ℝ)⟫_ℝ = v j' b := by simp [PiLp.inner_apply]
      rw [hin, Complex.ofReal_mul, Complex.ofReal_mul, smul_smul]; congr 1; ring
    simp_rw [hsm, ← Finset.smul_sum, hw i j', smul_zero]
  rw [h1, h2, sub_zero]

/-- **Appendix D.1** (`eq:pjp` first line, `main.tex:2298–2309`): parallel–parallel pairing
reduces via `jacOp_par_par_eq` to `νSq (δ^{i₁ i₂} δ^{i₁' i₂'} - δ^{i₁ i₁'} δ^{i₂ i₂'} +
δ^{i₁ i₂'} δ^{i₂ i₁'})`. -/
theorem superFieldJacOp_par_par_eq {M N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0) {νSq : ℝ}
    (hgram : gramMatrix v = νSq • 1) (A B : Fin p → Fin p → GenuineSuperAlg M) :
    superFieldJacOp T v (superParExpand v A) (superParExpand v B) =
      (νSq : ℂ) • ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((if i = j then (1 : ℂ) else 0) * (if i' = j' then 1 else 0) -
          (if i = i' then 1 else 0) * (if j = j' then 1 else 0) +
          (if i = j' then 1 else 0) * (if j = i' then 1 else 0)) • (A i i' * B j j') := by
  rw [superParExpand_eq_sum v A, superParExpand_eq_sum v B, superFieldJacOp_sum_left]
  simp_rw [superFieldJacOp_sum_right, superFieldJacOp_smul_smul, jacOp_par_par_eq hv hgram]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.smul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
  have hsing : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
      Matrix.of (Pi.single i₁ (Pi.single i' (1 : ℝ))) a c *
        ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) -
          (if a = c then 1 else 0) * (if b = d then 1 else 0) +
          (if a = d then 1 else 0) * (if b = c then 1 else 0)) *
        Matrix.of (Pi.single i₂ (Pi.single j' (1 : ℝ))) b d) =
      (if i₁ = i₂ then (1 : ℝ) else 0) * (if i' = j' then 1 else 0) -
        (if i₁ = i' then 1 else 0) * (if i₂ = j' then 1 else 0) +
        (if i₁ = j' then 1 else 0) * (if i₂ = i' then 1 else 0) := by
    rw [Finset.sum_eq_single i₁ (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
      fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]) (by simp),
      Finset.sum_eq_single i₂ (fun _ _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
        fun _ _ ↦ by simp [hb.symm]) (by simp),
      Finset.sum_eq_single i' (fun _ _ hc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hc.symm])
        (by simp), Finset.sum_eq_single j' (fun _ _ hd ↦ by simp [hd.symm]) (by simp)]; simp
  rw [hsing, Complex.ofReal_mul, ← smul_smul]; congr 1
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_zero, apply_ite Complex.ofReal]

/-- **Appendix D.2** (`main.tex:2318–2328`): parallel–transverse cross term vanishes. -/
theorem superFieldJacOp_par_perp_zero {M N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0)
    (hli : LinearIndependent ℝ v) (A : Fin p → Fin p → GenuineSuperAlg M)
    {W : Fin p → Fin N → GenuineSuperAlg M}
    (hw : ∀ i j : Fin p, ∑ a : Fin N, (v j a : ℂ) • W i a = 0) :
    superFieldJacOp T v (superParExpand v A) W = 0 := by
  rw [superParExpand_eq_sum v A]; conv_lhs => arg 4; rw [orth_eq_sum_perpProjector v hw]
  rw [superFieldJacOp_sum_left]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [superFieldJacOp_sum_right]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [superFieldJacOp_smul_smul, jacOp_par_perp_zero hv (fun i j ↦ by
    by_cases hi : i = q.1
    · subst hi; rw [Pi.single_eq_same]; exact inner_vec_perpProjector hli j _
    · simp [hi]), Complex.ofReal_zero, zero_smul]

/-- **Appendix D.2** (`main.tex:2318–2328`): transverse–parallel cross term vanishes. -/
theorem superFieldJacOp_perp_par_zero {M N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0)
    (hli : LinearIndependent ℝ v) {W : Fin p → Fin N → GenuineSuperAlg M}
    (hw : ∀ i j : Fin p, ∑ a : Fin N, (v j a : ℂ) • W i a = 0)
    (B : Fin p → Fin p → GenuineSuperAlg M) :
    superFieldJacOp T v W (superParExpand v B) = 0 := by
  conv_lhs => arg 3; rw [orth_eq_sum_perpProjector v hw]
  rw [superParExpand_eq_sum v B, superFieldJacOp_sum_left]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [superFieldJacOp_sum_right]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [superFieldJacOp_smul_smul, jacOp_perp_par_zero hv (fun i j ↦ by
    by_cases hi : i = q.1
    · subst hi; rw [Pi.single_eq_same]; exact inner_vec_perpProjector hli j _
    · simp [hi]), Complex.ofReal_zero, zero_smul]

private lemma jacOp_single_single {N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (i₁ i₂ : Fin p) (a₁ a₂ : Fin N) :
    jacOp T v (Pi.single i₂ (EuclideanSpace.single a₂ 1)) i₁ a₁ =
      (if i₁ = i₂ ∧ a₁ = a₂ then (1 : ℝ) else 0) - if i₁ = i₂ then 0 else
        T (Function.update (Function.update v i₁ (EuclideanSpace.single a₁ 1)) i₂
          (EuclideanSpace.single a₂ 1)) := by
  rw [jacOp_apply, Pi.sub_apply, PiLp.sub_apply, eigenOpFDeriv_apply_coord]; congr 1
  · by_cases hi : i₁ = i₂ <;> by_cases ha : a₁ = a₂ <;> simp [hi, ha]
  · by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), T.map_update_zero]
    · simp only [hi, ↓reduceIte]; rw [Finset.sum_eq_single i₂ (fun j _ hji₂ ↦ by
        rw [Pi.single_eq_of_ne hji₂, T.map_update_zero])
        (fun hi₂ ↦ absurd (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₂⟩) hi₂),
        Pi.single_eq_same]

/-- **Appendix D.3** (`eq:pjp` second line, `main.tex:1457–1460, 2330–2331`): transverse–transverse
pairing splits into the identity contraction minus the `T`-coupled term. -/
theorem superFieldJacOp_perp_eq {M N p : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (W₁ W₂ : Fin p → Fin N → GenuineSuperAlg M) :
    superFieldJacOp T v W₁ W₂ = (∑ i : Fin p, ∑ a : Fin N, W₁ i a * W₂ i a) -
      ∑ i₁ : Fin p, ∑ i₂ ∈ (Finset.univ : Finset (Fin p)).erase i₁, ∑ a₁ : Fin N, ∑ a₂ : Fin N,
        (T (Function.update (Function.update v i₁ (EuclideanSpace.single a₁ 1))
          i₂ (EuclideanSpace.single a₂ 1)) : ℂ) • (W₁ i₁ a₁ * W₂ i₂ a₂) := by
  simp_rw [superFieldJacOp_def, jacOp_single_single, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib]; congr 1
  · simp [ite_and, ite_smul]
  · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    have hz : (∑ a₁ : Fin N, ∑ a₂ : Fin N, ((if i₁ = i₁ then (0 : ℝ) else T (Function.update
        (Function.update v i₁ (EuclideanSpace.single a₁ 1)) i₁ (EuclideanSpace.single a₂ 1)) :
        ℝ) : ℂ) • (W₁ i₁ a₁ * W₂ i₁ a₂)) = 0 := by simp
    rw [hz, zero_add]; exact Finset.sum_congr rfl fun i₂ hi₂ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp [(Finset.ne_of_mem_erase hi₂).symm]

/-- Full Appendix D decomposition (`eq:pjp`, `main.tex:1455–1460, 2292–2331`) of
`superFieldJacOp T v Ψ₁ Ψ₂`. -/
theorem superFieldJacOp_split {M N p : ℕ} {T : AntisymTensor N p}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : eigenResidual T v = 0)
    (hli : LinearIndependent ℝ v) {νSq : ℝ} (hgram : gramMatrix v = νSq • 1)
    (Ψ₁ Ψ₂ : Fin p → Fin N → GenuineSuperAlg M) :
    superFieldJacOp T v Ψ₁ Ψ₂ =
      (νSq : ℂ) • ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((if i = j then (1 : ℂ) else 0) * (if i' = j' then 1 else 0) -
          (if i = i' then 1 else 0) * (if j = j' then 1 else 0) +
          (if i = j' then 1 else 0) * (if j = i' then 1 else 0)) •
          (superParCoords v Ψ₁ i i' * superParCoords v Ψ₂ j j') +
      ((∑ i : Fin p, ∑ a : Fin N, superPerpPart v Ψ₁ i a * superPerpPart v Ψ₂ i a) -
        ∑ i₁ : Fin p, ∑ i₂ ∈ (Finset.univ : Finset (Fin p)).erase i₁,
          ∑ a₁ : Fin N, ∑ a₂ : Fin N,
            (T (Function.update (Function.update v i₁ (EuclideanSpace.single a₁ 1))
              i₂ (EuclideanSpace.single a₂ 1)) : ℂ) •
              (superPerpPart v Ψ₁ i₁ a₁ * superPerpPart v Ψ₂ i₂ a₂)) := by
  have hbilin (X₁ X₂ Y₁ Y₂ : Fin p → Fin N → GenuineSuperAlg M) :
      superFieldJacOp T v (X₁ + X₂) (Y₁ + Y₂) = superFieldJacOp T v X₁ Y₁ +
        superFieldJacOp T v X₁ Y₂ + superFieldJacOp T v X₂ Y₁ + superFieldJacOp T v X₂ Y₂ := by
    simp only [superFieldJacOp_def, Pi.add_apply, add_mul, mul_add, smul_add,
      Finset.sum_add_distrib]; abel
  conv_lhs => rw [← superParExpand_add_superPerpPart v Ψ₁, ← superParExpand_add_superPerpPart v Ψ₂]
  rw [hbilin, superFieldJacOp_par_par_eq hv hgram,
    superFieldJacOp_par_perp_zero hv hli _ (inner_superPerpPart_eq_zero hli Ψ₂),
    superFieldJacOp_perp_par_zero hv hli (inner_superPerpPart_eq_zero hli Ψ₁),
    superFieldJacOp_perp_eq, add_zero, add_zero]

/-- Embedding of `perpField` into `ℝ^N` along an orthogonal basis `b`. -/
def perpFieldVec {N p m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin N))
    (α : Fin 6) (i : Fin p) (c : Fin N) : GenuineSuperAlg (p * m) :=
  ∑ a : Fin m, (b a c : ℂ) • perpField α i a

/-- Unfolding equality for `perpFieldVec`. -/
theorem perpFieldVec_def {N p m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin N))
    (α : Fin 6) (i : Fin p) (c : Fin N) :
    perpFieldVec b α i c = ∑ a : Fin m, (b a c : ℂ) • perpField α i a := by rfl

/-- Genuine 6-sector transverse `T`-coupling `Φ^{gen}_s` multiplying coordinate `T_s` in `eq:nst`
(`main.tex:1468`). -/
def genuineTensorCoupling {N p m : ℕ} (s : Fin p ↪o Fin N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N)) :
    GenuineSuperAlg (p * m) :=
  ∑ α : Fin 6, ∑ β : Fin 6, ∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i,
    ∑ a : Fin m, ∑ a' : Fin m, (gammaBlock α β *
      (basisAlt N p s (Function.update (Function.update v i (b a)) j (b a')) : ℂ)) •
      (perpField α i a * perpField β j a')

/-- Unfolding equality for `genuineTensorCoupling`. -/
theorem genuineTensorCoupling_def {N p m : ℕ} (s : Fin p ↪o Fin N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N)) :
    genuineTensorCoupling s v b = ∑ α : Fin 6, ∑ β : Fin 6, ∑ i : Fin p,
      ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i, ∑ a : Fin m, ∑ a' : Fin m,
        (gammaBlock α β * (basisAlt N p s (Function.update (Function.update v i (b a)) j
          (b a')) : ℂ)) • (perpField α i a * perpField β j a') := by rfl

/-- `T`-averaged genuine quartic interaction
`(4 α p!)⁻¹ ∑ s, (genuineTensorCoupling s v b)^2` (`eq:nsnot`, `main.tex:1491`). -/
def genuineQuarticAvg {N p m : ℕ} (α : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N)) :
    GenuineSuperAlg (p * m) :=
  ((4 * α * (p.factorial : ℝ))⁻¹ : ℂ) • ∑ s : Fin p ↪o Fin N, genuineTensorCoupling s v b ^ 2

/-- Unfolding equality for `genuineQuarticAvg`. -/
theorem genuineQuarticAvg_def {N p m : ℕ} (α : ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N)) :
    genuineQuarticAvg α v b = ((4 * α * (p.factorial : ℝ))⁻¹ : ℂ) •
      ∑ s : Fin p ↪o Fin N, genuineTensorCoupling s v b ^ 2 := by rfl

private lemma T_perp_coord_sum {N p m : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N))
    {i₁ i₂ : Fin p} (hi : i₁ ≠ i₂) (a a' : Fin m) :
    (∑ c₁ : Fin N, ∑ c₂ : Fin N, (b a c₁ : ℂ) * (b a' c₂ : ℂ) * (T (Function.update
      (Function.update v i₁ (EuclideanSpace.single c₁ 1)) i₂ (EuclideanSpace.single c₂ 1)) : ℂ)) =
    ∑ s : Fin p ↪o Fin N, (antisymTensorCoordEquiv N p T s : ℂ) *
      (basisAlt N p s (Function.update (Function.update v i₁ (b a)) i₂ (b a')) : ℂ) := by
  have hb1 : b a = ∑ c₁ : Fin N, b a c₁ • EuclideanSpace.single c₁ (1 : ℝ) := by
    ext c; simp [Pi.single_apply]
  have hb2 : b a' = ∑ c₂ : Fin N, b a' c₂ • EuclideanSpace.single c₂ (1 : ℝ) := by
    ext c; simp [Pi.single_apply]
  have hlin : T (Function.update (Function.update v i₁ (b a)) i₂ (b a')) =
      ∑ c₁ : Fin N, ∑ c₂ : Fin N, b a c₁ * b a' c₂ * T (Function.update (Function.update v i₁
        (EuclideanSpace.single c₁ 1)) i₂ (EuclideanSpace.single c₂ 1)) := by
    have hs1 : T (Function.update (Function.update v i₁ (b a)) i₂ (b a')) = ∑ c₁ : Fin N, b a c₁ •
        T (Function.update (Function.update v i₁ (EuclideanSpace.single c₁ 1)) i₂ (b a')) := by
      conv_lhs => rw [hb1, Function.update_comm hi, T.map_update_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [T.map_update_smul, Function.update_comm hi.symm]
    rw [hs1]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; conv_lhs => rw [hb2, T.map_update_sum]
    simp_rw [T.map_update_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hT := ((antisymTensorCoordEquiv N p).symm_apply_apply T).symm
  rw [antisymTensorCoordEquiv_symm_apply] at hT
  have hr := congrArg Complex.ofReal (hlin.symm.trans (by
    conv_lhs => rw [hT, alternating_finset_sum_apply]; simp only [smul_apply, smul_eq_mul]))
  simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hr

/-- Identification of the `T`-dependent term in `∑ α β, gammaBlock α β • superFieldJacOp` on
`perpFieldVec b` with `- ∑ s, T_s • genuineTensorCoupling s v b` (`eq:nst`, `main.tex:1468`). -/
theorem genuineTensorCoupling_eq_superFieldJacOp {N p m : ℕ} (T : AntisymTensor N p)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) {b : Fin m → EuclideanSpace ℝ (Fin N)}
    (hb : Orthonormal ℝ b) :
    ∑ α : Fin 6, ∑ β : Fin 6,
        gammaBlock α β • superFieldJacOp T v (perpFieldVec b α) (perpFieldVec b β) =
      (∑ α : Fin 6, ∑ β : Fin 6, ∑ i : Fin p, gammaBlock α β • perpDot α β i i) -
        ∑ s : Fin p ↪o Fin N,
          (antisymTensorCoordEquiv N p T s : ℂ) • genuineTensorCoupling s v b := by
  have hbb (a a' : Fin m) : ∑ c : Fin N, (b a c : ℂ) * (b a' c : ℂ) =
      if a = a' then (1 : ℂ) else 0 := by
    have h := orthonormal_iff_ite.mp hb a a'; rw [PiLp.inner_apply] at h
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, mul_comm, apply_ite Complex.ofReal] using
      congrArg Complex.ofReal h
  have hdot (α β : Fin 6) (i : Fin p) :
      ∑ c : Fin N, perpFieldVec b α i c * perpFieldVec b β i c = perpDot α β i i := by
    simp only [perpFieldVec_def, Finset.sum_mul]; simp only [Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    simp_rw [← Finset.sum_smul, hbb]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      perpDot_def]
  simp_rw [superFieldJacOp_perp_eq, hdot, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  let tc (i₁ i₂ : Fin p) (c₁ c₂ : Fin N) : ℂ :=
    T (Function.update (Function.update v i₁ (EuclideanSpace.single c₁ 1)) i₂
      (EuclideanSpace.single c₂ 1))
  let bc (s : Fin p ↪o Fin N) (i₁ i₂ : Fin p) (a a' : Fin m) : ℂ :=
    basisAlt N p s (Function.update (Function.update v i₁ (b a)) i₂ (b a'))
  have hpair (α β : Fin 6) (i₁ i₂ : Fin p) (hi₂ : i₂ ∈ Finset.univ.erase i₁) :
      (∑ c₁, ∑ c₂, gammaBlock α β • (tc i₁ i₂ c₁ c₂ • (perpFieldVec b α i₁ c₁ *
        perpFieldVec b β i₂ c₂))) = ∑ s : Fin p ↪o Fin N, (antisymTensorCoordEquiv N p T s : ℂ) •
        ∑ a, ∑ a', (gammaBlock α β * bc s i₁ i₂ a a') • (perpField α i₁ a * perpField β i₂ a') := by
    simp_rw [perpFieldVec_def, Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm,
      Finset.smul_sum, smul_smul]
    calc ∑ c₁, ∑ c₂, ∑ a, ∑ a', (gammaBlock α β * (tc i₁ i₂ c₁ c₂ * ((b a c₁ : ℂ) *
          (b a' c₂ : ℂ)))) • (perpField α i₁ a * perpField β i₂ a')
        = ∑ a, ∑ a', (gammaBlock α β * ∑ c₁, ∑ c₂, (b a c₁ : ℂ) * (b a' c₂ : ℂ) *
            tc i₁ i₂ c₁ c₂) • (perpField α i₁ a * perpField β i₂ a') := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp_rw [← Finset.sum_smul, Finset.mul_sum]
          exact congrArg (· • _)
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = _ := by
          simp_rw [show ∀ a a', (∑ c₁, ∑ c₂, (b a c₁ : ℂ) * (b a' c₂ : ℂ) * tc i₁ i₂ c₁ c₂) =
            ∑ s : Fin p ↪o Fin N, (antisymTensorCoordEquiv N p T s : ℂ) * bc s i₁ i₂ a a' from
            T_perp_coord_sum T v b (Finset.ne_of_mem_erase hi₂).symm, Finset.mul_sum,
            Finset.sum_smul]
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ congrArg (· • _) (by ring)
  have houter (α β : Fin 6) : (∑ i₁, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ c₁, ∑ c₂, gammaBlock α β •
      (tc i₁ i₂ c₁ c₂ • (perpFieldVec b α i₁ c₁ * perpFieldVec b β i₂ c₂))) =
      ∑ s : Fin p ↪o Fin N, (antisymTensorCoordEquiv N p T s : ℂ) • ∑ i₁,
        ∑ i₂ ∈ Finset.univ.erase i₁, ∑ a, ∑ a', (gammaBlock α β * bc s i₁ i₂ a a') •
          (perpField α i₁ a * perpField β i₂ a') := by
    rw [Finset.sum_congr rfl fun i₁ _ ↦ (Finset.sum_congr rfl fun i₂ hi₂ ↦
      hpair α β i₁ i₂ hi₂).trans Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm
  simp_rw [show ∀ α β, (∑ i₁, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ c₁, ∑ c₂, gammaBlock α β •
    ((T (Function.update (Function.update v i₁ (EuclideanSpace.single c₁ 1)) i₂
      (EuclideanSpace.single c₂ 1)) : ℂ) • (perpFieldVec b α i₁ c₁ * perpFieldVec b β i₂ c₂))) =
    _ from houter]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [genuineTensorCoupling_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.smul_sum]

/-- Vanishing of the `λ`–`Γ_{αβ} Ψ^{⊥ α} Ψ^{⊥ β}` cross term (`eq:nst` → `eq:nsnot`,
`main.tex:1484–1486`) when `b` is orthogonal to `v`. -/
theorem sum_genuineTensorCoupling_lam_cross_eq_zero {N p m : ℕ}
    {v lam : Fin p → EuclideanSpace ℝ (Fin N)} {b : Fin m → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ a : Fin m, ∀ j : Fin p, ⟪b a, v j⟫_ℝ = 0) :
    ∑ s : Fin p ↪o Fin N, ((∑ k : Fin p, basisAlt N p s (Function.update v k (lam k)) : ℝ) : ℂ) •
      genuineTensorCoupling s v b = 0 := by
  have h1 s : ((∑ k : Fin p, basisAlt N p s (Function.update v k (lam k)) : ℝ) : ℂ) •
      genuineTensorCoupling s v b = ∑ α : Fin 6, ∑ β : Fin 6, gammaBlock α β •
      (((∑ k : Fin p, basisAlt N p s (Function.update v k (lam k)) : ℝ) : ℂ) • ∑ i : Fin p,
        ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m, (basisAlt N p s (Function.update
          (Function.update v i (b a)) j (b a')) : ℂ) • (perpField α i a * perpField β j a')) := by
    rw [genuineTensorCoupling_def, Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.smul_sum, smul_smul]; refine Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ congrArg (· • _) (by ring)
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [← Finset.smul_sum]; simp only [← Complex.ofRealHom_eq_coe]
  rw [sum_basisAlt_update_lam_cross_zero Complex.ofRealHom horth, smul_zero]

private lemma perpField_four_mid {p m : ℕ} {α β γ δ : Fin 6} (hβ : 2 ≤ β.1) (hγ : 2 ≤ γ.1)
    (i₁ i₂ i₃ i₄ : Fin p) (a₁ a₂ a₃ a₄ : Fin m) : (perpField (p := p) (m := m) α i₁ a₁ *
      perpField β i₂ a₂) * (perpField γ i₃ a₃ * perpField δ i₄ a₄) =
      -((perpField α i₁ a₁ * perpField γ i₃ a₃) * (perpField β i₂ a₂ * perpField δ i₄ a₄)) := by
  rw [mul_assoc, ← mul_assoc (perpField β i₂ a₂), perpField_fermi_anticomm β γ hβ hγ,
    neg_mul, mul_neg, mul_assoc, mul_assoc]

private lemma perpField_four_flip {p m : ℕ} {α β γ δ : Fin 6} (hβ : 2 ≤ β.1)
    (hγ : 2 ≤ γ.1) (hδ : 2 ≤ δ.1) (i₁ i₂ i₃ i₄ : Fin p) (a₁ a₂ a₃ a₄ : Fin m) :
    (perpField (p := p) (m := m) α i₁ a₁ * perpField β i₂ a₂) * (perpField γ i₃ a₃ *
      perpField δ i₄ a₄) = -((perpField α i₁ a₁ * perpField δ i₄ a₄) *
      (perpField γ i₃ a₃ * perpField β i₂ a₂)) := by
  rw [perpField_fermi_anticomm γ δ hγ hδ, mul_neg, perpField_four_mid hβ hδ, neg_neg,
    perpField_fermi_anticomm β γ hβ hγ, mul_neg, mul_assoc]

private lemma sum_flavourDelta_eq {p m : ℕ}
    (F : Fin p → Fin p → Fin p → Fin p → GenuineSuperAlg (p * m)) :
    (∑ i, ∑ j, ∑ i', ∑ j', flavourDelta i j i' j' • F i j i' j') =
      ∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i, (F i j i j - F i j j i) := by
  have h1 i j : (∑ i', ∑ j', flavourDelta i j i' j' • F i j i' j') = F i j i j - F i j j i := by
    simp [flavourDelta_def, sub_smul, Finset.sum_sub_distrib, ite_and, ite_smul]
  simp_rw [h1]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, zero_add]

private lemma sum_erase_swap {α : Type*} [AddCommGroup α] {p : ℕ} (f : Fin p → Fin p → α) :
    (∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i, f j i) =
      ∑ i : Fin p, ∑ j ∈ (Finset.univ : Finset (Fin p)).erase i, f i j := by
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_comm

private abbrev gB {p m : ℕ} (i j : Fin p) (a a' : Fin m) : GenuineSuperAlg (p * m) :=
  perpField 0 i a * perpField 1 j a'

private abbrev gF {p m : ℕ} (κ : Fin 2) (i j : Fin p) (a a' : Fin m) : GenuineSuperAlg (p * m) :=
  perpField (if κ = 0 then 2 else 4) i a * perpField (if κ = 0 then 3 else 5) j a'

private lemma genuineQuartic_BB (p m : ℕ) : (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m,
    ∑ a' : Fin m, (-4 : ℂ) • (gB i j a a' * gB i j a a' - gB i j a a' * gB i j a' a +
      gB i j a a' * gB j i a' a - gB i j a a' * gB j i a a')) = (4 : ℂ) • quarticBB p m := by
  let bp (c : Fin 2) (i : Fin p) (a : Fin m) : GenuineBosRing (p * m) :=
    MvPolynomial.X (c, finProdFinEquiv (i, a))
  have hb0 i a : perpField (p := p) (m := m) 0 i a =
      algebraMap (GenuineBosRing (p * m)) (GenuineSuperAlg (p * m)) (bp 0 i a) := by
    rw [perpField_def, superField_def, bosPhi_def]
  have hb1 i a : perpField (p := p) (m := m) 1 i a =
      algebraMap (GenuineBosRing (p * m)) (GenuineSuperAlg (p * m)) (bp 1 i a) := by
    rw [perpField_def, superField_def, bosSigma_def]
  have hpt (i j : Fin p) (a a' : Fin m) : (gB i j a a' * gB i j a a' - gB i j a a' * gB i j a' a +
      gB i j a a' * gB j i a' a - gB i j a a' * gB j i a a') =
      ((perpField 0 i a * perpField 0 i a) *
      (perpField 1 j a' * perpField 1 j a') + (perpField 0 i a * perpField 1 i a) *
      (perpField 1 j a' * perpField 0 j a') - (perpField 0 i a * perpField 0 j a) *
      (perpField 1 j a' * perpField 1 i a') - (perpField 0 i a * perpField 1 j a) *
      (perpField 1 j a' * perpField 0 i a')) := by
    dsimp only [gB]; simp only [hb0, hb1, ← map_mul, ← map_sub, ← map_add]; congr 1; ring
  have hsum_aa (i j : Fin p) : (∑ a : Fin m, ∑ a' : Fin m, ((perpField 0 i a * perpField 0 i a) *
      (perpField 1 j a' * perpField 1 j a') + (perpField 0 i a * perpField 1 i a) *
      (perpField 1 j a' * perpField 0 j a') - (perpField 0 i a * perpField 0 j a) *
      (perpField 1 j a' * perpField 1 i a') - (perpField 0 i a * perpField 1 j a) *
      (perpField 1 j a' * perpField 0 i a'))) = (perpDot 0 0 i i * perpDot 1 1 j j +
      perpDot 0 1 i i * perpDot 1 0 j j) - (perpDot 0 0 i j * perpDot 1 1 j i +
      perpDot 0 1 i j * perpDot 1 0 j i) := by
    simp only [perpDot_def]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_sub]
  simp_rw [hpt, ← Finset.smul_sum, hsum_aa]; rw [quarticBB_def, sum_flavourDelta_eq, smul_neg,
    ← neg_smul]

private lemma bf_comm_rearr {p m : ℕ} (i₁ i₂ j₁ j₂ : Fin p) (fb ff : Fin 6)
    (a₁ a₂ b₁ b₂ : Fin m) :
    ((perpField 0 i₁ a₁ * perpField 1 i₂ a₂) * (perpField fb j₁ b₁ * perpField ff j₂ b₂) =
      (perpField 0 i₁ a₁ * perpField fb j₁ b₁) * (perpField 1 i₂ a₂ * perpField ff j₂ b₂) ∧
    (perpField 0 i₁ a₁ * perpField 1 i₂ a₂) * (perpField fb j₁ b₁ * perpField ff j₂ b₂) =
      (perpField 1 i₂ a₂ * perpField fb j₁ b₁) * (perpField 0 i₁ a₁ * perpField ff j₂ b₂)) ∧
    ((perpField fb j₁ b₁ * perpField ff j₂ b₂) * (perpField 0 i₁ a₁ * perpField 1 i₂ a₂) =
      (perpField 0 i₁ a₁ * perpField fb j₁ b₁) * (perpField 1 i₂ a₂ * perpField ff j₂ b₂) ∧
    (perpField fb j₁ b₁ * perpField ff j₂ b₂) * (perpField 0 i₁ a₁ * perpField 1 i₂ a₂) =
      (perpField 1 i₂ a₂ * perpField fb j₁ b₁) * (perpField 0 i₁ a₁ * perpField ff j₂ b₂)) := by
  have h0 : ∀ x : GenuineSuperAlg (p * m), perpField 0 i₁ a₁ * x = x * perpField 0 i₁ a₁ :=
    perpField_bos_comm 0 (Or.inl rfl) i₁ a₁
  have h1 : ∀ x : GenuineSuperAlg (p * m), perpField 1 i₂ a₂ * x = x * perpField 1 i₂ a₂ :=
    perpField_bos_comm 1 (Or.inr rfl) i₂ a₂
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc (perpField 1 _ _), h1, mul_assoc (perpField fb _ _), ← mul_assoc]
  · rw [h0, mul_assoc, ← mul_assoc (perpField 0 _ _), h0, mul_assoc (perpField fb _ _), ← mul_assoc]
  · rw [← mul_assoc, mul_assoc (perpField fb _ _), ← h0, ← mul_assoc, h1, mul_assoc,
      ← h0, ← mul_assoc]
  · rw [← mul_assoc, mul_assoc (perpField fb _ _), ← h1, ← mul_assoc, h0, mul_assoc]

private lemma genuineQuartic_BF_pair (p m : ℕ) (fb ff : Fin 6) :
    (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m,
      ((gB i j a a' * (perpField fb i a * perpField ff j a') +
          (perpField fb i a * perpField ff j a') * gB i j a a') -
        (gB i j a a' * (perpField fb i a' * perpField ff j a) +
          (perpField fb i a * perpField ff j a') * gB i j a' a) +
        (gB i j a a' * (perpField fb j a' * perpField ff i a) +
          (perpField fb i a * perpField ff j a') * gB j i a' a) -
        (gB i j a a' * (perpField fb j a * perpField ff i a') +
          (perpField fb i a * perpField ff j a') * gB j i a a'))) =
      (2 : ℂ) • ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        flavourDelta i j i' j' • (perpDot 0 fb i i' * perpDot 1 ff j j' +
          perpDot 1 fb i i' * perpDot 0 ff j j') := by
  have hterm (i j : Fin p) : (∑ a : Fin m, ∑ a' : Fin m,
      ((gB i j a a' * (perpField fb i a * perpField ff j a') +
          (perpField fb i a * perpField ff j a') * gB i j a a') -
        (gB i j a a' * (perpField fb i a' * perpField ff j a) +
          (perpField fb i a * perpField ff j a') * gB i j a' a) +
        (gB i j a a' * (perpField fb j a' * perpField ff i a) +
          (perpField fb i a * perpField ff j a') * gB j i a' a) -
        (gB i j a a' * (perpField fb j a * perpField ff i a') +
          (perpField fb i a * perpField ff j a') * gB j i a a'))) =
      ((2 : ℂ) • (perpDot 0 fb i i * perpDot 1 ff j j) -
        (2 : ℂ) • (perpDot 1 fb j i * perpDot 0 ff i j)) +
        ((perpDot 1 fb j j * perpDot 0 ff i i + perpDot 1 fb i i * perpDot 0 ff j j) -
        (perpDot 0 fb i j * perpDot 1 ff j i + perpDot 0 fb j i * perpDot 1 ff i j)) := by
    have hpt (a a' : Fin m) : ((gB i j a a' * (perpField fb i a * perpField ff j a') +
          (perpField fb i a * perpField ff j a') * gB i j a a') -
        (gB i j a a' * (perpField fb i a' * perpField ff j a) +
          (perpField fb i a * perpField ff j a') * gB i j a' a) +
        (gB i j a a' * (perpField fb j a' * perpField ff i a) +
          (perpField fb i a * perpField ff j a') * gB j i a' a) -
        (gB i j a a' * (perpField fb j a * perpField ff i a') +
          (perpField fb i a * perpField ff j a') * gB j i a a')) =
        ((perpField 0 i a * perpField fb i a) * (perpField 1 j a' * perpField ff j a') +
          (perpField 0 i a * perpField fb i a) * (perpField 1 j a' * perpField ff j a')) -
          ((perpField 1 j a' * perpField fb i a') * (perpField 0 i a * perpField ff j a) +
          (perpField 1 j a * perpField fb i a) * (perpField 0 i a' * perpField ff j a')) +
          ((perpField 1 j a' * perpField fb j a') * (perpField 0 i a * perpField ff i a) +
          (perpField 1 i a * perpField fb i a) * (perpField 0 j a' * perpField ff j a')) -
          ((perpField 0 i a * perpField fb j a) * (perpField 1 j a' * perpField ff i a') +
          (perpField 0 j a * perpField fb i a) * (perpField 1 i a' * perpField ff j a')) := by
      dsimp only [gB]
      rw [(bf_comm_rearr i j i j fb ff a a' a a').1.1, (bf_comm_rearr i j i j fb ff a a' a a').2.1,
        (bf_comm_rearr i j i j fb ff a a' a' a).1.2, (bf_comm_rearr i j i j fb ff a' a a a').2.2,
        (bf_comm_rearr i j j i fb ff a a' a' a).1.2, (bf_comm_rearr j i i j fb ff a' a a a').2.2,
        (bf_comm_rearr i j j i fb ff a a' a a').1.1, (bf_comm_rearr j i i j fb ff a a' a a').2.1]
    simp_rw [hpt]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have sw (f g : Fin m → GenuineSuperAlg (p * m)) :
        (∑ a : Fin m, ∑ a' : Fin m, f a' * g a) = ∑ a : Fin m, ∑ a' : Fin m, f a * g a' :=
      Finset.sum_comm
    rw [sw (fun a' ↦ perpField 1 j a' * perpField fb i a') _,
      sw (fun a' ↦ perpField 1 j a' * perpField fb j a') _]
    simp only [perpDot_def, two_smul]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; abel
  simp_rw [hterm]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_erase_swap (fun i j ↦ (2 : ℂ) • (perpDot 1 fb i j * perpDot 0 ff j i)),
    sum_erase_swap (fun i j ↦ perpDot 1 fb i i * perpDot 0 ff j j),
    sum_erase_swap (fun i j ↦ perpDot 0 fb i j * perpDot 1 ff j i), sum_flavourDelta_eq]
  simp_rw [Finset.smul_sum, two_smul]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

private lemma genuineQuartic_BF (p m : ℕ) : (((2 : ℂ) * Complex.I) • ∑ i : Fin p,
    ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m, ∑ κ : Fin 2,
      ((gB i j a a' * gF κ i j a a' + gF κ i j a a' * gB i j a a') -
        (gB i j a a' * gF κ i j a' a + gF κ i j a a' * gB i j a' a) +
        (gB i j a a' * gF κ j i a' a + gF κ i j a a' * gB j i a' a) -
        (gB i j a a' * gF κ j i a a' + gF κ i j a a' * gB j i a a'))) =
    (4 : ℂ) • quarticBF p m := by
  rw [← sum_pull_4 Finset.univ (fun _ ↦ Finset.univ.erase _) Finset.univ (fun _ ↦ Finset.univ)
      (fun κ i j a a' ↦ ((gB i j a a' * gF κ i j a a' + gF κ i j a a' * gB i j a a') -
        (gB i j a a' * gF κ i j a' a + gF κ i j a a' * gB i j a' a) +
        (gB i j a a' * gF κ j i a' a + gF κ i j a a' * gB j i a' a) -
        (gB i j a a' * gF κ j i a a' + gF κ i j a a' * gB j i a a'))),
    Finset.smul_sum, quarticBF_def, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [genuineQuartic_BF_pair p m (if κ = 0 then 2 else 4) (if κ = 0 then 3 else 5),
    smul_smul, smul_smul, mul_assoc (2 : ℂ), mul_comm Complex.I 2, ← mul_assoc,
    show (2 : ℂ) * 2 * Complex.I = 4 * Complex.I by norm_num]

private lemma genuineQuartic_FF_pair (p m : ℕ) {b₁ b₂ c₁ c₂ : Fin 6}
    (hb₂ : 2 ≤ b₂.1) (hc₁ : 2 ≤ c₁.1) (hc₂ : 2 ≤ c₂.1) :
    (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m,
      ((perpField b₁ i a * perpField b₂ j a') * (perpField c₁ i a * perpField c₂ j a') -
        (perpField b₁ i a * perpField b₂ j a') * (perpField c₁ i a' * perpField c₂ j a) +
        (perpField b₁ i a * perpField b₂ j a') * (perpField c₁ j a' * perpField c₂ i a) -
        (perpField b₁ i a * perpField b₂ j a') * (perpField c₁ j a * perpField c₂ i a'))) =
      -∑ i, ∑ j, ∑ i', ∑ j', flavourDelta i j i' j' • (perpDot b₁ c₁ i i' * perpDot b₂ c₂ j j' +
        perpDot b₁ c₂ i i' * perpDot c₁ b₂ j' j) := by
  rw [sum_flavourDelta_eq, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpt (a a' : Fin m) :
      ((perpField b₁ i a * perpField b₂ j a') * (perpField c₁ i a * perpField c₂ j a') -
      (perpField b₁ i a * perpField b₂ j a') * (perpField c₁ i a' * perpField c₂ j a) +
      (perpField b₁ i a * perpField b₂ j a') * (perpField c₁ j a' * perpField c₂ i a) -
      (perpField b₁ i a * perpField b₂ j a') * (perpField c₁ j a * perpField c₂ i a')) =
      -((perpField b₁ i a * perpField c₁ i a) * (perpField b₂ j a' * perpField c₂ j a') +
        (perpField b₁ i a * perpField c₂ i a) * (perpField c₁ j a' * perpField b₂ j a') -
        (perpField b₁ i a * perpField c₁ j a) * (perpField b₂ j a' * perpField c₂ i a') -
        (perpField b₁ i a * perpField c₂ j a) * (perpField c₁ i a' * perpField b₂ j a')) := by
    rw [perpField_four_mid hb₂ hc₁, perpField_four_flip hb₂ hc₁ hc₂,
      perpField_four_flip hb₂ hc₁ hc₂, perpField_four_mid hb₂ hc₁]; abel
  simp_rw [hpt, Finset.sum_neg_distrib]; congr 1
  simp only [perpDot_def]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_sub]

private lemma genuineQuartic_FF (p m : ℕ) :
    (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m, ∑ κ : Fin 2,
      ∑ κ' : Fin 2, (gF κ i j a a' * gF κ' i j a a' - gF κ i j a a' * gF κ' i j a' a +
        gF κ i j a a' * gF κ' j i a' a - gF κ i j a a' * gF κ' j i a a')) =
      (4 : ℂ) • quarticFF p m := by
  rw [← sum_pull_4 Finset.univ (fun _ ↦ Finset.univ.erase _) Finset.univ (fun _ ↦ Finset.univ)
      (fun κ i j a a' ↦ ∑ κ' : Fin 2, (gF κ i j a a' * gF κ' i j a a' -
        gF κ i j a a' * gF κ' i j a' a + gF κ i j a a' * gF κ' j i a' a -
        gF κ i j a a' * gF κ' j i a a')),
    quarticFF_def, smul_smul, show (4 : ℂ) * -(1 / 4 : ℂ) = -1 by norm_num, neg_one_smul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [← sum_pull_4 Finset.univ (fun _ ↦ Finset.univ.erase _) Finset.univ (fun _ ↦ Finset.univ)
      (fun κ' i j a a' ↦ gF κ i j a a' * gF κ' i j a a' - gF κ i j a a' * gF κ' i j a' a +
        gF κ i j a a' * gF κ' j i a' a - gF κ i j a a' * gF κ' j i a a'), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun κ' _ ↦ ?_
  exact genuineQuartic_FF_pair p m (by fin_cases κ <;> decide)
    (by fin_cases κ' <;> decide) (by fin_cases κ' <;> decide)

private lemma g_quad_expand {M : Type*} [Ring M] [Module ℂ M] [SMulCommClass ℂ M M]
    [IsScalarTower ℂ M M] (B₁ B₂ B₃ B₄ : M) (F₁ F₂ F₃ F₄ : Fin 2 → M) :
    let G (B : M) (F : Fin 2 → M) := ((2 : ℂ) * Complex.I) • B + ∑ κ : Fin 2, F κ
    G B₁ F₁ * G B₁ F₁ - G B₁ F₁ * G B₂ F₂ + G B₁ F₁ * G B₃ F₃ - G B₁ F₁ * G B₄ F₄ =
      (-4 : ℂ) • (B₁ * B₁ - B₁ * B₂ + B₁ * B₃ - B₁ * B₄) +
        ((2 : ℂ) * Complex.I) • ∑ κ : Fin 2, ((B₁ * F₁ κ + F₁ κ * B₁) -
          (B₁ * F₂ κ + F₁ κ * B₂) + (B₁ * F₃ κ + F₁ κ * B₃) - (B₁ * F₄ κ + F₁ κ * B₄)) +
        ∑ κ : Fin 2, ∑ κ' : Fin 2, (F₁ κ * F₁ κ' - F₁ κ * F₂ κ' + F₁ κ * F₃ κ' - F₁ κ * F₄ κ') := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Fin.sum_univ_two,
    smul_add, smul_sub, show ((2 : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I) = -4 by
      rw [mul_mul_mul_comm, Complex.I_mul_I]; norm_num]; abel

private lemma sum4_add3 {p m : ℕ} {M : Type*} [AddCommMonoid M]
    (X Y Z : Fin p → Fin p → Fin m → Fin m → M) :
    (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m,
      (X i j a a' + Y i j a a' + Z i j a a')) =
      (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m, X i j a a') +
        (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m, Y i j a a') +
        (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m, Z i j a a') := by
  simp_rw [Finset.sum_add_distrib]

private lemma sum4_smul {p m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] (c : ℂ)
    (X : Fin p → Fin p → Fin m → Fin m → M) :
    (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m, c • X i j a a') =
      c • ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m, X i j a a' := by
  simp_rw [← Finset.smul_sum]

private lemma genuineTensorCoupling_eq_G {N p m : ℕ} (s : Fin p ↪o Fin N)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) (b : Fin m → EuclideanSpace ℝ (Fin N)) :
    genuineTensorCoupling s v b =
      ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m,
        (basisAlt N p s (Function.update (Function.update v i (b a)) j (b a')) : ℂ) •
          (((2 : ℂ) * Complex.I) • gB i j a a' + ∑ κ : Fin 2, gF κ i j a a') := by
  rw [genuineTensorCoupling_def]
  simp_rw [show ∀ α : Fin 6, (∑ β : Fin 6, ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i,
      ∑ a : Fin m, ∑ a' : Fin m, (gammaBlock α β * (basisAlt N p s (Function.update
        (Function.update v i (b a)) j (b a')) : ℂ)) • (perpField α i a * perpField β j a')) =
      ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin m, ∑ a' : Fin m, ∑ β : Fin 6,
        (gammaBlock α β * (basisAlt N p s (Function.update (Function.update v i (b a)) j
          (b a')) : ℂ)) • (perpField α i a * perpField β j a') from fun α ↦
      sum_pull_4 Finset.univ (fun _ ↦ Finset.univ.erase _) Finset.univ (fun _ ↦ Finset.univ) _]
  rw [sum_pull_4 Finset.univ (fun _ ↦ Finset.univ.erase _) Finset.univ (fun _ ↦ Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  have hF : (∑ κ : Fin 2, gF κ i j a a') =
      perpField 2 i a * perpField 3 j a' + perpField 4 i a * perpField 5 j a' := by
    simp [gF, Fin.sum_univ_two]
  have hgb : (∑ α : Fin 6, ∑ β : Fin 6, gammaBlock α β •
      ((basisAlt N p s (Function.update (Function.update v i (b a)) j (b a')) : ℂ) •
        (perpField α i a * perpField β j a'))) =
      ((2 : ℂ) * Complex.I) • ((basisAlt N p s (Function.update (Function.update v i (b a)) j
        (b a')) : ℂ) • (perpField 0 i a * perpField 1 j a')) +
      (basisAlt N p s (Function.update (Function.update v i (b a)) j (b a')) : ℂ) •
        (perpField 2 i a * perpField 3 j a') +
      (basisAlt N p s (Function.update (Function.update v i (b a)) j (b a')) : ℂ) •
        (perpField 4 i a * perpField 5 j a') := by
    simp only [Fin.sum_univ_six, Fin.isValue, gammaBlock_def, Matrix.of_apply]; simp [add_assoc]
  conv_lhs => simp only [← smul_smul]
  rw [hgb, smul_comm ((2 : ℂ) * Complex.I), ← smul_add, ← smul_add, add_assoc, ← hF]

/-- Under transverse orthonormality `b ⊥ v` and `gramMatrix v = νSq • 1`, the `T`-averaged
genuine quartic interaction `genuineQuarticAvg α v b` equals
`(νSq ^ (p - 2) / (α * p!)) • quarticAction p m` (`eq:nsnot`, `main.tex:1491`). -/
theorem genuineQuarticAvg_eq_quarticAction {N p m : ℕ} (α νSq : ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} {b : Fin m → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ a : Fin m, ∀ j : Fin p, ⟪b a, v j⟫_ℝ = 0)
    (hb : Orthonormal ℝ b) (hgram : gramMatrix v = νSq • 1) :
    genuineQuarticAvg α v b =
      ((νSq ^ (p - 2) / (α * (p.factorial : ℝ)) : ℝ) : ℂ) • quarticAction p m := by
  have hsq : ∑ s : Fin p ↪o Fin N, genuineTensorCoupling s v b ^ 2 =
      ((νSq ^ (p - 2) : ℝ) : ℂ) • (4 : ℂ) • quarticAction p m := by
    simp_rw [genuineTensorCoupling_eq_G, ← Complex.ofRealHom_eq_coe]
    rw [sum_basisAlt_quad_collapse Complex.ofRealHom νSq horth hb hgram _]
    simp_rw [g_quad_expand]
    rw [sum4_add3, sum4_smul ((2 : ℂ) * Complex.I), genuineQuartic_BB p m, genuineQuartic_BF p m,
      genuineQuartic_FF p m, ← smul_add, ← smul_add, ← quarticAction_eq_BB_add_BF_add_FF,
      Complex.ofRealHom_eq_coe]
  rw [genuineQuarticAvg_def, hsq, smul_smul, smul_smul]; congr 1; norm_cast
  by_cases hα : α = 0
  · simp [hα]
  · field_simp [hα, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)]

/-! ### 4. Non-Vacuity Witness on `detTensor3` / `stdFrame3` and Transverse Embedding -/

/-- Non-vacuity witness instantiating `tensorLamPairing`, `integral_cexp_I_tensorLamPairing`,
`superFieldJacOp_split`, `sum_transFermiTensorCoupling_lam_cross_eq_zero`,
`sum_genuineTensorCoupling_lam_cross_eq_zero`, and `genuineQuarticAvg_eq_quarticAction` on
`detTensor3` / `stdFrame3` (`p = N = 3`) and a transverse embedding (`p = 3, N = 4, m = 1`). -/
theorem stdFrame3_tensorGaussianIntegration_witness {α : ℝ} (hα : 0 < α)
    (Ψ₁ Ψ₂ : Fin 3 → Fin 3 → GenuineSuperAlg 1) :
    let lam3 : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ if i = 0 then EuclideanSpace.single 0 (1 : ℝ) else 0
    let v₄ : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i.castSucc 1
    let b₄ : Fin 1 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ EuclideanSpace.single 3 1
    lam3 ≠ 0 ∧ tensorLamPairing (by decide : 1 ≤ 3) detTensor3 stdFrame3 lam3 = 1 ∧
      (@MeasureTheory.integral (AntisymTensor 3 3) ℂ _ _ (antisymTensorMeasurableSpace 3 3)
          (tensorGaussianMeasure 3 3 α) (fun T ↦ Complex.exp (Complex.I *
            (tensorLamPairing (by decide : 1 ≤ 3) T stdFrame3 lam3 : ℂ))) =
        Complex.exp (-(((24 * α)⁻¹ : ℝ) : ℂ))) ∧
      superFieldJacOp detTensor3 stdFrame3 Ψ₁ Ψ₂ =
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ i' : Fin 3, ∑ j' : Fin 3,
          ((if i = j then (1 : ℂ) else 0) * (if i' = j' then 1 else 0) -
            (if i = i' then 1 else 0) * (if j = j' then 1 else 0) +
            (if i = j' then 1 else 0) * (if j = i' then 1 else 0)) •
            (superParCoords stdFrame3 Ψ₁ i i' * superParCoords stdFrame3 Ψ₂ j j')) ∧
      (∀ a : Fin 1, ∀ j : Fin 3, ⟪b₄ a, v₄ j⟫_ℝ = 0) ∧
      (∀ lam4 : Fin 3 → EuclideanSpace ℝ (Fin 4),
        (∑ s : Fin 3 ↪o Fin 4, (∑ k : Fin 3, basisAlt 4 3 s (Function.update v₄ k (lam4 k))) •
            transFermiTensorCoupling s v₄ b₄ = 0) ∧
        (∑ s : Fin 3 ↪o Fin 4, ((∑ k : Fin 3, basisAlt 4 3 s (Function.update v₄ k (lam4 k)) :
            ℝ) : ℂ) • genuineTensorCoupling s v₄ b₄ = 0)) ∧
      ((∑ i : Fin 3, bfDot (R := ℝ) 3 1 i i) + transFermiQuarticAvg α v₄ b₄ =
        transFourFermiAction 3 1 (1 / (24 * α)) ∧
        genuineQuarticAvg α v₄ b₄ = (((6 * α)⁻¹ : ℝ) : ℂ) • quarticAction 3 1) := by
  intro lam3 v₄ b₄
  have hgram3 : gramMatrix stdFrame3 = (1 : ℝ) • 1 := by
    ext i j; simp [gramMatrix_apply, PiLp.inner_apply, Matrix.one_apply, eq_comm]
  have hli3 : LinearIndependent ℝ stdFrame3 := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [stdFrame3_apply, Pi.single_apply, eq_comm] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) hc
  have hperp0 (Ψ : Fin 3 → Fin 3 → GenuineSuperAlg 1) : superPerpPart stdFrame3 Ψ = 0 := by
    ext i a; simp [superPerpPart_def, superParExpand_def, superParCoords_def, hgram3,
      stdFrame3_apply, Matrix.one_apply]
  have horth4 : ∀ a : Fin 1, ∀ j : Fin 3, ⟪b₄ a, v₄ j⟫_ℝ = 0 := fun _ j ↦ by
    fin_cases j <;> simp [b₄, v₄, PiLp.inner_apply]
  have hb4 : Orthonormal ℝ b₄ := orthonormal_iff_ite.mpr fun a₁ a₂ ↦ by
    fin_cases a₁; fin_cases a₂; simp [b₄]
  have hgram4 : gramMatrix v₄ = (1 : ℝ) • 1 := by
    ext i j; simp [v₄, gramMatrix_apply, PiLp.inner_apply, Matrix.one_apply, Fin.castSucc_inj]
  have hne_lam : lam3 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
    simpa [lam3] using congrArg (fun f : Fin 3 → EuclideanSpace ℝ (Fin 3) ↦ f 0 0) h0)
  refine ⟨hne_lam, ?_, ?_, ?_, horth4, fun _ ↦
    ⟨sum_transFermiTensorCoupling_lam_cross_eq_zero horth4,
    sum_genuineTensorCoupling_lam_cross_eq_zero horth4⟩, ?_, ?_⟩
  · rw [tensorLamPairing_eq_sum_update, Fin.sum_univ_three,
      show Function.update stdFrame3 0 (lam3 0) = stdFrame3 by
        ext i a; by_cases hi : i = 0 <;> simp [hi, lam3], detTensor3_apply,
      show (Matrix.of fun i j : Fin 3 ↦ stdFrame3 i j) = 1 by
        ext i j; simp [Matrix.one_apply, eq_comm], Matrix.det_one,
      detTensor3_apply, Matrix.det_eq_zero_of_row_eq_zero 1 (fun _ ↦ by simp [lam3]),
      detTensor3_apply, Matrix.det_eq_zero_of_row_eq_zero 2 (fun _ ↦ by simp [lam3])]; ring
  · rw [integral_cexp_I_tensorLamPairing (by decide : 1 ≤ 3) hα stdFrame3 lam3]
    have hsq : ∑ s : Fin 3 ↪o Fin 3,
        (∑ i : Fin 3, basisAlt 3 3 s (Function.update stdFrame3 i (lam3 i))) ^ 2 = 1 := by
      simp_rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hswap (i : Fin 3) : (∑ s : Fin 3 ↪o Fin 3, ∑ j : Fin 3,
            basisAlt 3 3 s (Function.update stdFrame3 i (lam3 i)) *
              basisAlt 3 3 s (Function.update stdFrame3 j (lam3 j))) =
          ∑ j : Fin 3, ∑ s : Fin 3 ↪o Fin 3, basisAlt 3 3 s (Function.update stdFrame3 i (lam3 i)) *
            basisAlt 3 3 s (Function.update stdFrame3 j (lam3 j)) := Finset.sum_comm
      simp_rw [hswap, sum_basisAlt_mul]
      have h00 : (Matrix.of fun k l : Fin 3 ↦ ⟪Function.update stdFrame3 0 (lam3 0) k,
          Function.update stdFrame3 0 (lam3 0) l⟫_ℝ).det = 1 := by
        rw [show (Matrix.of fun k l : Fin 3 ↦ ⟪Function.update stdFrame3 0 (lam3 0) k,
            Function.update stdFrame3 0 (lam3 0) l⟫_ℝ) = 1 by
          ext k l; by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
            simp [hk, hl, lam3, Matrix.one_apply, PiLp.inner_apply, eq_comm], Matrix.det_one]
      have hoff i j (hij : i ≠ 0 ∨ j ≠ 0) : (Matrix.of fun k l : Fin 3 ↦ ⟪Function.update
          stdFrame3 i (lam3 i) k, Function.update stdFrame3 j (lam3 j) l⟫_ℝ).det = 0 := by
        rcases hij with hi | hj
        · exact Matrix.det_eq_zero_of_row_eq_zero i fun _ ↦ by simp [lam3, hi]
        · exact Matrix.det_eq_zero_of_column_eq_zero j fun _ ↦ by simp [lam3, hj]
      simp [Fin.sum_univ_three, h00, hoff]
    rw [hsq, mul_one, show (4 * α * ((3 : ℕ).factorial : ℝ)) = 24 * α by norm_num; ring]
  · rw [superFieldJacOp_split detTensor3_unitEigenpair_and_injectiveNorm.2.2.1 hli3 hgram3,
      hperp0 Ψ₁, hperp0 Ψ₂]; simp
  · rw [sum_bfDot_add_transFermiQuarticAvg_eq α 1 horth4 hb4 hgram4, one_pow,
      show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]; ring_nf
  · rw [genuineQuarticAvg_eq_quarticAction α 1 horth4 hb4 hgram4, one_pow,
      show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]; ring_nf

end Papers.arxiv_2510_20398
