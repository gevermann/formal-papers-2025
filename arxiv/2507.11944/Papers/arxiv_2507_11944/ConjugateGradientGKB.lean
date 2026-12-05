module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, Fei Lu, "Automatic reproducing
   kernel and regularization for learning convolution kernels", arXiv:2507.11944 (v1),
   https://arxiv.org/abs/2507.11944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Papers.arxiv_2507_11944.DiscreteAndAlgorithms
public import Papers.arxiv_2507_11944.RepresenterTikhonov

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Conjugate Gradient in RKHS, Restricted Hilbert Space, and Reduced Operator

Formalization of the first half of Section 2.4 and Appendix A of Li and Lu (`arXiv:2507.11944`)
under standard Lean axioms: the forward evaluation operator `evalForwardCLM`, RKHS- and
coefficient-space Krylov subspaces (`rkhsKrylovSubspace`, `coeffKrylovSubspace`), the conjugate
gradient representer theorem (Theorem 2, eqs. (13)–(18)), the restricted Hilbert space
`(N(Σ)^⊥, ⟨·,·⟩_Σ)` (`SigmaInnerSpace`), the reduced operator `tildeT` and its adjoint identity,
and monotonicity properties of the CG iterates. The Golub–Kahan bidiagonalization recursion,
Theorem 3, matrix bidiagonalization, and Krylov hybrid regularization are formalized in
`GolubKahanHybrid.lean`.
-/

public section

namespace Papers.arxiv_2507_11944

open scoped BigOperators InnerProductSpace Matrix

/-! ### Private linear algebra and abstract CG helpers -/

private lemma toEuclideanLin_apply_coord {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) (p : ι) :
    (M.toEuclideanLin y) p = ∑ q : κ, M p q * y q := by
  change (Matrix.toLpLin 2 2 M y) p = ∑ q : κ, M p q * y q
  rw [Matrix.toLpLin_apply]; rfl

private lemma toEuclideanLin_mul_apply {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 A B) x

private lemma toEuclideanLin_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ∀ (k : ℕ) (x : EuclideanSpace ℝ ι),
      (A ^ k).toEuclideanLin x = ((A.toEuclideanLin : Module.End ℝ _) ^ k) x
  | 0, x => by
    ext p; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  | k + 1, x => by
    rw [pow_succ, pow_succ, toEuclideanLin_mul_apply, mul_apply_eq_comp,
      toEuclideanLin_pow_apply A k]

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change y.ofLp ⬝ᵥ star (M *ᵥ x.ofLp) = (M *ᵥ y.ofLp) ⬝ᵥ star x.ofLp
  rw [star_trivial, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    show Mᵀ = M from by
      ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq i) j]

private lemma finrank_range_toEuclideanLin_eq_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = M.rank := by
  let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  have hmap : (LinearMap.range M.toEuclideanLin).map e.toLinearMap =
      LinearMap.range M.mulVecLin := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x.ofLp, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨M.toEuclideanLin (WithLp.toLp 2 x), ⟨WithLp.toLp 2 x, rfl⟩, rfl⟩
  rw [Matrix.rank, ← hmap, LinearEquiv.finrank_map_eq]

private lemma finrank_krylovSubspace_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Module.End ℝ V) (b : V) (k : ℕ) :
    Module.finrank ℝ (A.krylovSubspace b k) ≤ k := by
  classical
  have hset : (fun j : ℕ ↦ (A ^ j) b) '' Set.Iio k =
      Set.range (fun i : Fin k ↦ (A ^ i.1) b) := by
    ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i.1, i.2, hx⟩⟩
  rw [Module.End.krylovSubspace_def, hset]
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin k ↦ (A ^ i.1) b))
      ≤ (Set.range fun i : Fin k ↦ (A ^ i.1) b).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Fin k) := by
        rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = k := Fintype.card_fin k

private lemma pow_apply_mem_krylovSubspace_succ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Module.End ℝ V) (b : V) {k : ℕ} {x : V} (hx : x ∈ A.krylovSubspace b k) :
    A x ∈ A.krylovSubspace b (k + 1) := by
  rw [Module.End.krylovSubspace_def] at hx
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hx
  rcases hy with ⟨j, hj, rfl⟩
  change (A * A ^ j) b ∈ A.krylovSubspace b (k + 1)
  rw [← pow_succ']
  exact A.pow_apply_mem_krylovSubspace b (Nat.succ_lt_succ hj)

/-- Abstract conjugate gradient state `(c_k, r_k, d_k)` for a symmetric positive definite
endomorphism `A` on a real inner product space `V`. -/
private noncomputable def abstractCGState {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (A : Module.End ℝ V) (b : V) : ℕ → V × V × V
  | 0 => (0, b, b)
  | k + 1 =>
    let st := abstractCGState A b k
    let c := st.1
    let r := st.2.1
    let d := st.2.2
    let α := ⟪r, r⟫_ℝ / ⟪d, A d⟫_ℝ
    let c' := c + α • d
    let r' := r - α • A d
    let γ := ⟪r', r'⟫_ℝ / ⟪r, r⟫_ℝ
    (c', r', r' + γ • d)

private lemma abstractCG_invariants {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Module.End ℝ V}
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hpd : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ) (b : V) :
    ∀ k : ℕ,
      let st := abstractCGState A b k
      st.2.1 = b - A st.1 ∧
      st.1 ∈ A.krylovSubspace b k ∧
      st.2.2 ∈ A.krylovSubspace b (k + 1) ∧
      (∀ w ∈ A.krylovSubspace b k, ⟪st.2.1, w⟫_ℝ = 0) ∧
      (∀ j < k, ⟪A st.2.2, (abstractCGState A b j).2.2⟫_ℝ = 0) ∧
      (st.2.1 = 0 → st.2.2 = 0) ∧
      ⟪st.2.2, st.2.1⟫_ℝ = ⟪st.2.1, st.2.1⟫_ℝ ∧
      0 ≤ ⟪st.1, st.2.2⟫_ℝ ∧
      (st.2.1 ≠ 0 →
        (∀ j ≤ k, (abstractCGState A b j).2.1 ≠ 0) ∧
        Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ (abstractCGState A b j.1).2.2) =
          A.krylovSubspace b (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
  cases k with
  | zero =>
    refine ⟨by simp [abstractCGState], by simp [abstractCGState],
      by simp [abstractCGState],
      by simp [abstractCGState], fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun h ↦ h, rfl, by simp [abstractCGState], fun hb ↦ ⟨fun j hj ↦ ?_, ?_⟩⟩
    · rw [Nat.le_zero.mp hj]; exact hb
    · rw [Module.End.krylovSubspace_one]
      have hset : Set.range (fun j : Fin 1 ↦ (abstractCGState A b j.1).2.2) = {b} := by
        ext x; simp [abstractCGState]
      rw [hset]
  | succ k =>
    rcases ih k (Nat.lt_succ_self k) with
      ⟨hr_eq, hc_mem, hd_mem, hr_orth, hd_conj, hr0_d0, hdr, hcd, hnz⟩
    set st := abstractCGState A b k
    set c := st.1; set r := st.2.1; set d := st.2.2
    set α := ⟪r, r⟫_ℝ / ⟪d, A d⟫_ℝ
    set c' := c + α • d
    set r' := r - α • A d
    set γ := ⟪r', r'⟫_ℝ / ⟪r, r⟫_ℝ
    set d' := r' + γ • d
    have hst' : abstractCGState A b (k + 1) = (c', r', d') := rfl
    change r' = b - A c' ∧ c' ∈ A.krylovSubspace b (k + 1) ∧
      d' ∈ A.krylovSubspace b (k + 2) ∧ (∀ w ∈ A.krylovSubspace b (k + 1), ⟪r', w⟫_ℝ = 0) ∧
      (∀ j < k + 1, ⟪A d', (abstractCGState A b j).2.2⟫_ℝ = 0) ∧
      (r' = 0 → d' = 0) ∧ ⟪d', r'⟫_ℝ = ⟪r', r'⟫_ℝ ∧ 0 ≤ ⟪c', d'⟫_ℝ ∧
      (r' ≠ 0 → (∀ j ≤ k + 1, (abstractCGState A b j).2.1 ≠ 0) ∧
        Submodule.span ℝ (Set.range fun j : Fin (k + 2) ↦ (abstractCGState A b j.1).2.2) =
          A.krylovSubspace b (k + 2))
    have hr'_eq : r' = b - A c' := by
      simp only [r', c', map_add, map_smul, hr_eq]; abel
    have hc'_mem : c' ∈ A.krylovSubspace b (k + 1) :=
      Submodule.add_mem _ (A.krylovSubspace_mono b (Nat.le_succ k) hc_mem)
        (Submodule.smul_mem _ α hd_mem)
    have hr'_mem : r' ∈ A.krylovSubspace b (k + 2) := by
      have hrm : r ∈ A.krylovSubspace b (k + 1) := by
        rw [hr_eq]
        exact Submodule.sub_mem _ (A.mem_krylovSubspace_self (Nat.succ_pos k))
          (pow_apply_mem_krylovSubspace_succ A b hc_mem)
      exact Submodule.sub_mem _ (A.krylovSubspace_mono b (Nat.le_succ _) hrm)
        (Submodule.smul_mem _ α (pow_apply_mem_krylovSubspace_succ A b hd_mem))
    have hd'_mem : d' ∈ A.krylovSubspace b (k + 2) :=
      Submodule.add_mem _ hr'_mem
        (Submodule.smul_mem _ γ (A.krylovSubspace_mono b (Nat.le_succ _) hd_mem))
    by_cases hr0 : r = 0
    · have hd0 : d = 0 := hr0_d0 hr0
      have hα0 : α = 0 := by simp [α, hr0]
      have hc'eq : c' = c := by simp [c', hα0]
      have hr'0 : r' = 0 := by simp [r', hr0, hα0]
      have hγ0 : γ = 0 := by simp [γ, hr'0]
      have hd'0 : d' = 0 := by simp [d', hr'0, hγ0]
      refine ⟨hr'_eq, hc'_mem, hd'_mem, fun w _ ↦ by simp [hr'0],
        fun j _ ↦ by simp [hd'0], fun _ ↦ hd'0, by simp [hr'0, hd'0],
        by simp [hd'0], fun h ↦ absurd hr'0 h⟩
    · have hrr_pos : 0 < ⟪r, r⟫_ℝ := real_inner_self_pos.mpr hr0
      have hd_ne : d ≠ 0 := by
        intro hd0; rw [hd0, inner_zero_left] at hdr; linarith
      have hdAd_pos : 0 < ⟪d, A d⟫_ℝ := hpd d hd_ne
      have hα_pos : 0 < α := div_pos hrr_pos hdAd_pos
      have hγ_nn : 0 ≤ γ := div_nonneg (real_inner_self_nonneg) hrr_pos.le
      obtain ⟨hnz_all, hspan_k⟩ := hnz hr0
      have hr'_orth_d : ∀ j : Fin (k + 1), ⟪r', (abstractCGState A b j.1).2.2⟫_ℝ = 0 := by
        intro j
        by_cases hjk : j.1 = k
        · have hj_eq : (abstractCGState A b j.1).2.2 = d := by rw [hjk]
          rw [hj_eq, show r' = r - α • A d from rfl, inner_sub_left, real_inner_smul_left,
            real_inner_comm d r, hdr, hsym d d]
          simp only [α, div_mul_cancel₀ _ hdAd_pos.ne', sub_self]
        · have hjlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hjk
          have hdj_mem : (abstractCGState A b j.1).2.2 ∈ A.krylovSubspace b k := by
            have hle : j.1 + 1 ≤ k := hjlt
            have h1 := (ih j.1 (Nat.lt_trans hjlt (Nat.lt_succ_self k))).2.2.1
            exact A.krylovSubspace_mono b hle h1
          have h1 : ⟪r, (abstractCGState A b j.1).2.2⟫_ℝ = 0 := hr_orth _ hdj_mem
          have h2 : ⟪A d, (abstractCGState A b j.1).2.2⟫_ℝ = 0 := hd_conj j.1 hjlt
          simp [r', inner_sub_left, real_inner_smul_left, h1, h2]
      have hr'_orth : ∀ w ∈ A.krylovSubspace b (k + 1), ⟪r', w⟫_ℝ = 0 := by
        intro w hw
        rw [← hspan_k] at hw
        refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_right _)
          (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
          (fun s u _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hw
        rcases hy with ⟨j, rfl⟩
        exact hr'_orth_d j
      have hd'_conj : ∀ j < k + 1, ⟪A d', (abstractCGState A b j).2.2⟫_ℝ = 0 := by
        intro j hj
        by_cases hjk : j = k
        · have hj_eq : (abstractCGState A b j).2.2 = d := by rw [hjk]
          rw [hj_eq]
          have hAd : A d = α⁻¹ • (r - r') := by
            simp only [r', sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
          have hr_mem : r ∈ A.krylovSubspace b (k + 1) := by
            rw [hr_eq]
            exact Submodule.sub_mem _ (A.mem_krylovSubspace_self (Nat.succ_pos k))
              (pow_apply_mem_krylovSubspace_succ A b hc_mem)
          have hr'r : ⟪r', r⟫_ℝ = 0 := hr'_orth r hr_mem
          have hr'Ad : ⟪r', A d⟫_ℝ = -α⁻¹ * ⟪r', r'⟫_ℝ := by
            rw [hAd, real_inner_smul_right, inner_sub_right, hr'r, zero_sub, mul_neg]
            ring
          rw [show d' = r' + γ • d from rfl, map_add, map_smul, inner_add_left,
            real_inner_smul_left, hsym r' d, hr'Ad, hsym d d]
          simp only [γ, α]
          field_simp [hrr_pos.ne', hdAd_pos.ne']
          ring
        · have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
          have hdj_mem : (abstractCGState A b j).2.2 ∈ A.krylovSubspace b k := by
            have h1 := (ih j (Nat.lt_trans hjlt (Nat.lt_succ_self k))).2.2.1
            exact A.krylovSubspace_mono b hjlt h1
          have hAdj_mem : A (abstractCGState A b j).2.2 ∈ A.krylovSubspace b (k + 1) :=
            pow_apply_mem_krylovSubspace_succ A b hdj_mem
          rw [show d' = r' + γ • d from rfl, map_add, map_smul, inner_add_left,
            real_inner_smul_left, hsym r', hr'_orth _ hAdj_mem, hd_conj j hjlt, mul_zero,
            add_zero]
      have hr'0_d'0 : r' = 0 → d' = 0 := fun h ↦ by simp [d', γ, h]
      have hd'r' : ⟪d', r'⟫_ℝ = ⟪r', r'⟫_ℝ := by
        rw [show d' = r' + γ • d from rfl, inner_add_left, real_inner_smul_left,
          real_inner_comm r' d, hr'_orth d hd_mem, mul_zero, add_zero]
      have hc'd' : 0 ≤ ⟪c', d'⟫_ℝ := by
        rw [show d' = r' + γ • d from rfl, inner_add_right, real_inner_comm r' c',
          hr'_orth c' hc'_mem, zero_add, real_inner_smul_right]
        refine mul_nonneg hγ_nn ?_
        rw [show c' = c + α • d from rfl, inner_add_left, real_inner_smul_left]
        nlinarith [real_inner_self_nonneg (x := d)]
      refine ⟨hr'_eq, hc'_mem, hd'_mem, hr'_orth, hd'_conj, hr'0_d'0, hd'r', hc'd', fun hr'ne ↦ ?_⟩
      have hnz_all' : ∀ j ≤ k + 1, (abstractCGState A b j).2.1 ≠ 0 := by
        intro j hj
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact hnz_all j (Nat.lt_succ_iff.mp hlt)
        · exact hr'ne
      refine ⟨hnz_all', ?_⟩
      have hle : Submodule.span ℝ
          (Set.range fun j : Fin (k + 2) ↦ (abstractCGState A b j.1).2.2) ≤
            A.krylovSubspace b (k + 2) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hlt | heq
        · exact A.krylovSubspace_mono b (Nat.succ_le_succ hlt.le)
            (ih j.1 hlt).2.2.1
        · dsimp only; rw [heq]; exact hd'_mem
      have hlin : LinearIndependent ℝ
          (fun j : Fin (k + 2) ↦ (abstractCGState A b j.1).2.2) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hinner : ⟪A (abstractCGState A b i.1).2.2,
            ∑ j : Fin (k + 2), g j • (abstractCGState A b j.1).2.2⟫_ℝ = 0 := by
          rw [hg, inner_zero_right]
        rw [inner_sum] at hinner
        have hdiag : ∑ j : Fin (k + 2),
            ⟪A (abstractCGState A b i.1).2.2, g j • (abstractCGState A b j.1).2.2⟫_ℝ =
            g i * ⟪(abstractCGState A b i.1).2.2, A (abstractCGState A b i.1).2.2⟫_ℝ := by
          rw [Finset.sum_eq_single i]
          · rw [real_inner_smul_right, hsym]
          · intro j _ hji
            rw [real_inner_smul_right]
            have h0 : ⟪A (abstractCGState A b i.1).2.2, (abstractCGState A b j.1).2.2⟫_ℝ = 0 := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
              · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hilt | hieq
                · exact (ih i.1 hilt).2.2.2.2.1 j.1 hlt
                · rw [hieq]; exact hd'_conj j.1 (hieq ▸ hlt)
              · rw [hsym, real_inner_comm]
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hjlt | hjeq
                · exact (ih j.1 hjlt).2.2.2.2.1 i.1 hgt
                · rw [hjeq]; exact hd'_conj i.1 (hjeq ▸ hgt)
            rw [h0, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hdiag] at hinner
        have hdi_ne : (abstractCGState A b i.1).2.2 ≠ 0 := by
          intro h0
          have hri := hnz_all' i.1 (Nat.lt_succ_iff.mp i.2)
          have hri_pos : 0 < ⟪(abstractCGState A b i.1).2.1,
              (abstractCGState A b i.1).2.1⟫_ℝ := real_inner_self_pos.mpr hri
          have hdr_i : ⟪(abstractCGState A b i.1).2.2, (abstractCGState A b i.1).2.1⟫_ℝ =
              ⟪(abstractCGState A b i.1).2.1, (abstractCGState A b i.1).2.1⟫_ℝ := by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hilt | hieq
            · exact (ih i.1 hilt).2.2.2.2.2.2.1
            · rw [hieq]; exact hd'r'
          rw [h0, inner_zero_left] at hdr_i
          linarith
        exact (mul_eq_zero.mp hinner).resolve_right (hpd _ hdi_ne).ne'
      have hdim_eq : Module.finrank ℝ (Submodule.span ℝ
          (Set.range fun j : Fin (k + 2) ↦ (abstractCGState A b j.1).2.2)) = k + 2 := by
        simpa using finrank_span_eq_card hlin
      exact Submodule.eq_of_le_of_finrank_le hle
        ((finrank_krylovSubspace_le A b (k + 2)).trans_eq hdim_eq.symm)

private lemma abstractCG_norm_mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Module.End ℝ V}
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hpd : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ) (b : V) {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) :
    ‖(abstractCGState A b l₁).1‖ ≤ ‖(abstractCGState A b l₂).1‖ := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    obtain ⟨_, _, _, _, _, hr0_d0, hdr, hcd, _⟩ := abstractCG_invariants hsym hpd b m
    set st := abstractCGState A b m
    set α := ⟪st.2.1, st.2.1⟫_ℝ / ⟪st.2.2, A st.2.2⟫_ℝ
    have hα_nn : 0 ≤ α := by
      by_cases hr0 : st.2.1 = 0
      · simp [α, hr0]
      · have hd_ne : st.2.2 ≠ 0 := by
          intro hd0; rw [hd0, inner_zero_left] at hdr
          linarith [real_inner_self_pos.mpr hr0]
        exact div_nonneg real_inner_self_nonneg (hpd _ hd_ne).le
    have hsq : ‖st.1‖ ^ 2 ≤ ‖st.1 + α • st.2.2‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul]
      nlinarith [sq_nonneg (‖α‖ * ‖st.2.2‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### 1. Forward Evaluation Operator `T` and Krylov Subspaces -/

variable {n₀ J : ℕ} [NeZero n₀] [NeZero J] {g : Fin n₀ → Fin J → ℝ → ℝ}
variable (hg : IsUniformlyBounded g) (hZ : 0 < normalizationConst g)

/-- Forward evaluation operator `T : AutoRKHS →L[ℝ] ℝ^{n₀ J}`, `(T φ)_{kj} = ⟨ξ_{kj}, φ⟩`. -/
noncomputable def evalForwardCLM :
    AutoRKHS hg hZ →L[ℝ] EuclideanSpace ℝ (Fin n₀ × Fin J) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ WithLp.toLp 2 fun p : Fin n₀ × Fin J ↦ ⟪autoBasis hg hZ p.1 p.2, φ⟫_ℝ
      map_add' := fun φ₁ φ₂ ↦ by ext p; simp [inner_add_right]
      map_smul' := fun r φ ↦ by ext p; simp [real_inner_smul_right] }
    (Real.sqrt (∑ p : Fin n₀ × Fin J, ‖autoBasis hg hZ p.1 p.2‖ ^ 2))
    (fun φ ↦ by
      have hsq : ‖WithLp.toLp 2 (fun p : Fin n₀ × Fin J ↦
            ⟪autoBasis hg hZ p.1 p.2, φ⟫_ℝ)‖ ^ 2 ≤
          (Real.sqrt (∑ p : Fin n₀ × Fin J, ‖autoBasis hg hZ p.1 p.2‖ ^ 2) * ‖φ‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, ← mul_pow]
        have hcs := abs_real_inner_le_norm (autoBasis hg hZ p.1 p.2) φ
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)

/-- Entrywise evaluation of `evalForwardCLM`. -/
@[simp] theorem evalForwardCLM_apply (φ : AutoRKHS hg hZ) (p : Fin n₀ × Fin J) :
    evalForwardCLM hg hZ φ p = ⟪autoBasis hg hZ p.1 p.2, φ⟫_ℝ := by rfl

/-- `evalForwardCLM` agrees coordinatewise with the forward convolution operator `forwardOp`. -/
theorem evalForwardCLM_apply_eq_forwardOp (φ : AutoRKHS hg hZ) (p : Fin n₀ × Fin J) :
    evalForwardCLM hg hZ φ p = forwardOp g (AutoRKHS.toLp hg hZ φ : ℝ → ℝ) p.1 p.2 := by
  rw [evalForwardCLM_apply, inner_autoBasis_eq_forwardOp]

/-- Squared Euclidean residual `‖T φ - f‖₂² = n₀ J · E_D(φ)`. -/
theorem norm_sq_evalForwardCLM_sub (f : Fin n₀ → Fin J → ℝ) (φ : AutoRKHS hg hZ) :
    ‖evalForwardCLM hg hZ φ - obsVec f‖ ^ 2 =
      ((n₀ : ℝ) * (J : ℝ)) * empiricalLoss g f (AutoRKHS.toLp hg hZ φ : ℝ → ℝ) := by
  have hnJ : ((n₀ : ℝ) * (J : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n₀)) (Nat.cast_ne_zero.mpr (NeZero.ne J))
  rw [empiricalLoss_def, ← mul_assoc, mul_one_div_cancel hnJ, one_mul,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.sub_apply, evalForwardCLM_apply_eq_forwardOp, obsVec_apply,
    Real.norm_eq_abs, sq_abs]

/-- The `l`-th RKHS-Krylov subspace `H_l = K_l(T^* T, T^* f)` in `AutoRKHS`. -/
noncomputable def rkhsKrylovSubspace (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    Submodule ℝ (AutoRKHS hg hZ) :=
  Module.End.krylovSubspace
    (((evalForwardCLM hg hZ).adjoint.comp (evalForwardCLM hg hZ)).toLinearMap)
    ((evalForwardCLM hg hZ).adjoint (obsVec f)) l

/-- Definitional expansion of `rkhsKrylovSubspace`. -/
theorem rkhsKrylovSubspace_def (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    rkhsKrylovSubspace hg hZ f l =
      Module.End.krylovSubspace
        (((evalForwardCLM hg hZ).adjoint.comp (evalForwardCLM hg hZ)).toLinearMap)
        ((evalForwardCLM hg hZ).adjoint (obsVec f)) l := by rfl

/-- The `l`-th coefficient Krylov subspace `K_l = span {Σ^i Σ⁺ f}_{i=1}^l` in `ℝ^{n₀ J}`. -/
noncomputable def coeffKrylovSubspace (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n₀ × Fin J)) :=
  Submodule.span ℝ (Set.image (fun i : Fin l ↦
    ((autoGramMatrix hg hZ) ^ (i.1 + 1) *
      (autoGramMatrix hg hZ).hermitianPseudoInverse).toEuclideanLin (obsVec f)) Set.univ)

/-- Definitional expansion of `coeffKrylovSubspace`. -/
theorem coeffKrylovSubspace_def (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    coeffKrylovSubspace hg hZ f l =
      Submodule.span ℝ (Set.image (fun i : Fin l ↦
        ((autoGramMatrix hg hZ) ^ (i.1 + 1) *
          (autoGramMatrix hg hZ).hermitianPseudoInverse).toEuclideanLin (obsVec f)) Set.univ) := by
  rfl

/-- `coeffKrylovSubspace` equals `K_l(Σ, P_{range Σ} f)`. -/
theorem coeffKrylovSubspace_eq_krylovSubspace (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    coeffKrylovSubspace hg hZ f l =
      Module.End.krylovSubspace (autoGramMatrix hg hZ).toEuclideanLin
        ((autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)) l := by
  rw [coeffKrylovSubspace_def, Module.End.krylovSubspace_def]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Iio]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i.1, i.2, ?_⟩
    rw [← toEuclideanLin_pow_apply, ← toEuclideanLin_mul_apply, Matrix.hermitianRangeProj_def,
      ← Matrix.mul_assoc, ← pow_succ]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [← toEuclideanLin_pow_apply, ← toEuclideanLin_mul_apply, Matrix.hermitianRangeProj_def,
      ← Matrix.mul_assoc, ← pow_succ]

/-! ### 2. Theorem 2 (`prop:representorIR`) and Restricted Hilbert Space `(N(Σ)^⊥, ⟨·,·⟩_Σ)` -/

/-- Forward evaluation on an orthogonal decomposition: `T(π(c) + ξ) = Σ c` for `ξ ⊥ H_0`. -/
theorem evalForwardCLM_add_orthogonal (c : EuclideanSpace ℝ (Fin n₀ × Fin J))
    {ξ : AutoRKHS hg hZ} (hξ : ξ ∈ (autoBasisSpan hg hZ)ᗮ) :
    evalForwardCLM hg hZ (basisSynthesisMap hg hZ c + ξ) =
      (autoGramMatrix hg hZ).toEuclideanLin c := by
  ext p
  rw [evalForwardCLM_apply, inner_autoBasis_add_orthogonal hg hZ c hξ p]

/-- Commutative diagram 1: `T ∘ π = Σ`. -/
theorem evalForwardCLM_comp_basisSynthesisMap (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    evalForwardCLM hg hZ (basisSynthesisMap hg hZ c) =
      (autoGramMatrix hg hZ).toEuclideanLin c := by
  simpa using evalForwardCLM_add_orthogonal hg hZ c (Submodule.zero_mem _)

private lemma evalForwardCLM_adjoint_eq_basisSynthesisMap (y : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    (evalForwardCLM hg hZ).adjoint y = basisSynthesisMap hg hZ y := by
  refine ext_inner_left ℝ fun φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, basisSynthesisMap_apply, inner_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, evalForwardCLM_apply, real_inner_smul_right,
    real_inner_comm]

/-- Commutative diagram 2: `T^* = π ∘ (Σ⁺ Σ)`. -/
theorem evalForwardCLM_adjoint_eq (y : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    (evalForwardCLM hg hZ).adjoint y =
      basisSynthesisMap hg hZ (((autoGramMatrix hg hZ).hermitianPseudoInverse *
        autoGramMatrix hg hZ).toEuclideanLin y) := by
  rw [evalForwardCLM_adjoint_eq_basisSynthesisMap]
  have hker : (autoGramMatrix hg hZ).toEuclideanLin
      (y - ((autoGramMatrix hg hZ).hermitianPseudoInverse *
        autoGramMatrix hg hZ).toEuclideanLin y) = 0 := by
    rw [map_sub, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      Matrix.mul_hermitianPseudoInverse_mul (autoGramMatrix_isHermitian hg hZ), sub_self]
  have h0 := (ker_basisSynthesisMap_eq_ker_autoGramMatrix hg hZ _).mpr hker
  rwa [map_sub, sub_eq_zero] at h0

/-- Iterated normal operator on synthesized functions: `(T^* T)^i (π c) = π (Σ^i c)`. -/
theorem normalOp_pow_basisSynthesisMap (i : ℕ) (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    ((((evalForwardCLM hg hZ).adjoint.comp (evalForwardCLM hg hZ)).toLinearMap :
        Module.End ℝ _) ^ i)
        (basisSynthesisMap hg hZ c) =
      basisSynthesisMap hg hZ (((autoGramMatrix hg hZ) ^ i).toEuclideanLin c) := by
  induction i generalizing c with
  | zero =>
    rw [pow_zero, pow_zero]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', toEuclideanLin_mul_apply, ih]
    change (evalForwardCLM hg hZ).adjoint (evalForwardCLM hg hZ (basisSynthesisMap hg hZ _)) = _
    rw [evalForwardCLM_comp_basisSynthesisMap, evalForwardCLM_adjoint_eq_basisSynthesisMap]

/-- Iterated normal operator on `T^* f`: `(T^* T)^i (T^* f) = π (Σ^{i+1} Σ⁺ f)`. -/
theorem normalOp_pow_adjoint_obsVec (f : Fin n₀ → Fin J → ℝ) (i : ℕ) :
    ((((evalForwardCLM hg hZ).adjoint.comp (evalForwardCLM hg hZ)).toLinearMap :
        Module.End ℝ _) ^ i)
        ((evalForwardCLM hg hZ).adjoint (obsVec f)) =
      basisSynthesisMap hg hZ (((autoGramMatrix hg hZ) ^ (i + 1) *
        (autoGramMatrix hg hZ).hermitianPseudoInverse).toEuclideanLin (obsVec f)) := by
  rw [evalForwardCLM_adjoint_eq, normalOp_pow_basisSynthesisMap, ← toEuclideanLin_mul_apply,
    ← (Matrix.commute_hermitianPseudoInverse (autoGramMatrix hg hZ)).eq, ← Matrix.mul_assoc,
    ← pow_succ]

/-- The `l`-th RKHS-Krylov subspace is the image of `K_l` under `π`: `H_l = π(K_l)`. -/
theorem rkhsKrylovSubspace_eq_map_coeffKrylovSubspace (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    rkhsKrylovSubspace hg hZ f l =
      (coeffKrylovSubspace hg hZ f l).map (basisSynthesisMap hg hZ).toLinearMap := by
  rw [rkhsKrylovSubspace_def, Module.End.krylovSubspace_def, coeffKrylovSubspace_def,
    Submodule.map_span]
  congr 1; ext φ
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, (normalOp_pow_adjoint_obsVec hg hZ f i).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.1, i.2, normalOp_pow_adjoint_obsVec hg hZ f i.1⟩

/-- Kernel of `T`: `N(T) = H_0^⊥`. -/
theorem ker_evalForwardCLM :
    LinearMap.ker (evalForwardCLM hg hZ).toLinearMap = (autoBasisSpan hg hZ)ᗮ := by
  ext φ
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal,
    autoBasisSpan_def]
  constructor
  · intro hφ ψ hψ
    refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_left _)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [real_inner_smul_left, hu, mul_zero]) hψ
    rcases hy with ⟨p, rfl⟩
    have hp := congrArg (fun v : EuclideanSpace ℝ (Fin n₀ × Fin J) ↦ v p) hφ
    simpa [evalForwardCLM_apply] using hp
  · intro hφ
    ext p
    exact hφ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Range of `T`: `R(T) = R(Σ)`. -/
theorem range_evalForwardCLM :
    LinearMap.range (evalForwardCLM hg hZ).toLinearMap =
      LinearMap.range (autoGramMatrix hg hZ).toEuclideanLin := by
  let _ := hasOrthogonalProjection_autoBasisSpan hg hZ
  ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨φ, rfl⟩
    have hmem : (autoBasisSpan hg hZ).starProjection φ ∈
        LinearMap.range (basisSynthesisMap hg hZ).toLinearMap := by
      rw [basisSynthesisMap_range_eq_autoBasisSpan]
      exact Submodule.starProjection_apply_mem _ φ
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    have hdecomp : φ = basisSynthesisMap hg hZ c +
        (φ - (autoBasisSpan hg hZ).starProjection φ) := by
      change φ = (basisSynthesisMap hg hZ).toLinearMap c + _
      rw [hc, add_sub_cancel]
    conv_rhs => rw [hdecomp]
    exact (evalForwardCLM_add_orthogonal hg hZ c
      (Submodule.sub_starProjection_mem_orthogonal φ)).symm
  · rintro ⟨c, rfl⟩
    exact ⟨basisSynthesisMap hg hZ c, evalForwardCLM_comp_basisSynthesisMap hg hZ c⟩

/-- Dimension of `R(T)` equals `rank Σ`. -/
theorem finrank_range_evalForwardCLM :
    Module.finrank ℝ (LinearMap.range (evalForwardCLM hg hZ).toLinearMap) =
      (autoGramMatrix hg hZ).rank := by
  rw [range_evalForwardCLM, finrank_range_toEuclideanLin_eq_rank]

/-- Orthogonal complement of `N(Σ)` in `ℝ^{n₀ J}`. -/
noncomputable def sigmaRangeSubspace :
    Submodule ℝ (EuclideanSpace ℝ (Fin n₀ × Fin J)) :=
  (LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin)ᗮ

/-- Definitional expansion of `sigmaRangeSubspace`. -/
theorem sigmaRangeSubspace_def :
    sigmaRangeSubspace hg hZ = (LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin)ᗮ := by rfl

/-- `N(Σ)^⊥ = R(Σ)` because `Σ` is real symmetric. -/
theorem sigmaRangeSubspace_eq_range :
    sigmaRangeSubspace hg hZ = LinearMap.range (autoGramMatrix hg hZ).toEuclideanLin := by
  have hH := autoGramMatrix_isHermitian hg hZ
  ext x
  rw [sigmaRangeSubspace_def, Submodule.mem_orthogonal]
  constructor
  · intro hx
    rw [← Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hH]
    have hdiff_ker : x - (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin x ∈
        LinearMap.ker (autoGramMatrix hg hZ).toEuclideanLin := by
      rw [LinearMap.mem_ker, map_sub, ← toEuclideanLin_mul_apply,
        Matrix.mul_hermitianRangeProj_eq hH, sub_self]
    have h0 : ⟪x - (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin x, x⟫_ℝ = 0 :=
      hx _ hdiff_ker
    have hproj_orth :
        ⟪x - (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin x,
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin x⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_toEuclideanLin_symm (Matrix.isHermitian_hermitianRangeProj _),
        ← toEuclideanLin_mul_apply, Matrix.hermitianRangeProj_mul_self, sub_self]
    have hnorm0 :
        ⟪x - (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin x,
          x - (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin x⟫_ℝ = 0 := by
      rw [inner_sub_right, h0, hproj_orth, sub_zero]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)).symm
  · rintro ⟨y, rfl⟩ z hz
    rw [LinearMap.mem_ker] at hz
    rw [← inner_toEuclideanLin_symm hH, hz, inner_zero_left]

/-- Dimension of `N(Σ)^⊥` equals `rank Σ`. -/
theorem finrank_sigmaRangeSubspace :
    Module.finrank ℝ (sigmaRangeSubspace hg hZ) = (autoGramMatrix hg hZ).rank := by
  rw [sigmaRangeSubspace_eq_range, finrank_range_toEuclideanLin_eq_rank]

private lemma proj_sub_orth_range (y v : EuclideanSpace ℝ (Fin n₀ × Fin J))
    (hv : v ∈ LinearMap.range (autoGramMatrix hg hZ).toEuclideanLin) :
    ⟪v, (1 - (autoGramMatrix hg hZ).hermitianRangeProj).toEuclideanLin y⟫_ℝ = 0 := by
  have hH := autoGramMatrix_isHermitian hg hZ
  have hv_fix : (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin v = v :=
    (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hH v).mpr hv
  rw [map_sub, LinearMap.sub_apply, inner_sub_right]
  have h1 : (1 : Matrix (Fin n₀ × Fin J) (Fin n₀ × Fin J) ℝ).toEuclideanLin y = y := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [h1, ← inner_toEuclideanLin_symm (Matrix.isHermitian_hermitianRangeProj _), hv_fix, sub_self]

/-- Pythagorean decomposition of the least-squares objective (eq. (18)). -/
theorem projected_ls_pythagoras (f : Fin n₀ → Fin J → ℝ) (φ : AutoRKHS hg hZ) :
    ‖evalForwardCLM hg hZ φ - obsVec f‖ ^ 2 =
      ‖evalForwardCLM hg hZ φ -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
        ‖(1 - (autoGramMatrix hg hZ).hermitianRangeProj).toEuclideanLin (obsVec f)‖ ^ 2 := by
  have h1 : (1 : Matrix (Fin n₀ × Fin J) (Fin n₀ × Fin J) ℝ).toEuclideanLin (obsVec f) =
      obsVec f := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hsplit : evalForwardCLM hg hZ φ - obsVec f =
      (evalForwardCLM hg hZ φ -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)) -
        (1 - (autoGramMatrix hg hZ).hermitianRangeProj).toEuclideanLin (obsVec f) := by
    rw [map_sub, LinearMap.sub_apply, h1]; abel
  have hv_mem : evalForwardCLM hg hZ φ -
      (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) ∈
        LinearMap.range (autoGramMatrix hg hZ).toEuclideanLin := by
    refine Submodule.sub_mem _ ?_ ?_
    · rw [← range_evalForwardCLM]; exact ⟨φ, rfl⟩
    · rw [Matrix.hermitianRangeProj_def, toEuclideanLin_mul_apply]; exact ⟨_, rfl⟩
  rw [hsplit, norm_sub_sq_real, proj_sub_orth_range hg hZ (obsVec f) _ hv_mem]
  ring

private lemma projected_ls_pythagoras_gram (f : Fin n₀ → Fin J → ℝ)
    (c : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ ^ 2 =
      ‖(autoGramMatrix hg hZ).toEuclideanLin c -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
        ‖(1 - (autoGramMatrix hg hZ).hermitianRangeProj).toEuclideanLin (obsVec f)‖ ^ 2 := by
  have h := projected_ls_pythagoras hg hZ f (basisSynthesisMap hg hZ c)
  rwa [evalForwardCLM_comp_basisSynthesisMap] at h

private lemma inner_sigma_pos_of_mem_sigmaRange {x : EuclideanSpace ℝ (Fin n₀ × Fin J)}
    (hx : x ∈ sigmaRangeSubspace hg hZ) (hne : x ≠ 0) :
    0 < ⟪x, (autoGramMatrix hg hZ).toEuclideanLin x⟫_ℝ := by
  have hnn : 0 ≤ ⟪x, (autoGramMatrix hg hZ).toEuclideanLin x⟫_ℝ := by
    rw [← norm_sq_basisSynthesisMap hg hZ x]; positivity
  refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
  have hπ0 : basisSynthesisMap hg hZ x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_sq_basisSynthesisMap, ← h0]))
  have hker : (autoGramMatrix hg hZ).toEuclideanLin x = 0 :=
    (ker_basisSynthesisMap_eq_ker_autoGramMatrix hg hZ x).mp hπ0
  have horth : ⟪x, x⟫_ℝ = 0 := hx x hker
  exact inner_self_eq_zero.mp horth

private lemma sigma_injective_on_sigmaRange {x y : EuclideanSpace ℝ (Fin n₀ × Fin J)}
    (hx : x ∈ sigmaRangeSubspace hg hZ) (hy : y ∈ sigmaRangeSubspace hg hZ)
    (heq : (autoGramMatrix hg hZ).toEuclideanLin x = (autoGramMatrix hg hZ).toEuclideanLin y) :
    x = y := by
  by_contra hne
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hpos := inner_sigma_pos_of_mem_sigmaRange hg hZ (Submodule.sub_mem _ hx hy) hsub_ne
  rw [map_sub, heq, sub_self, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-! ### 3. Restricted Hilbert Space `(N(Σ)^⊥, ⟨·,·⟩_Σ)` and Reduced Operator `T̃` -/

/-- The restricted finite-dimensional Hilbert space `(N(Σ)^⊥, ⟨·,·⟩_Σ)` with inner product
`⟨x, y⟩_Σ = xᵀ Σ y`. -/
structure SigmaInnerSpace where
  /-- Underlying vector in `N(Σ)^⊥`. -/
  val : sigmaRangeSubspace hg hZ

/-- Extensionality for `SigmaInnerSpace`. -/
@[ext] theorem SigmaInnerSpace.ext {x y : SigmaInnerSpace hg hZ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance instAddCommGroupSigmaInnerSpace : AddCommGroup (SigmaInnerSpace hg hZ) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := SigmaInnerSpace.ext hg hZ (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := SigmaInnerSpace.ext hg hZ (zero_add _)
  add_zero _ := SigmaInnerSpace.ext hg hZ (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := SigmaInnerSpace.ext hg hZ (zero_smul _ _)
  nsmul_succ _ _ := SigmaInnerSpace.ext hg hZ (succ_nsmul _ _)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' _ := SigmaInnerSpace.ext hg hZ (zero_smul _ _)
  zsmul_succ' n x := SigmaInnerSpace.ext hg hZ (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := SigmaInnerSpace.ext hg hZ (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := SigmaInnerSpace.ext hg hZ (neg_add_cancel _)
  add_comm _ _ := SigmaInnerSpace.ext hg hZ (add_comm _ _)
  sub_eq_add_neg _ _ := SigmaInnerSpace.ext hg hZ (sub_eq_add_neg _ _)

noncomputable instance instModuleSigmaInnerSpace : Module ℝ (SigmaInnerSpace hg hZ) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := SigmaInnerSpace.ext hg hZ (one_smul _ _)
  mul_smul _ _ _ := SigmaInnerSpace.ext hg hZ (mul_smul _ _ _)
  smul_zero _ := SigmaInnerSpace.ext hg hZ (smul_zero _)
  smul_add _ _ _ := SigmaInnerSpace.ext hg hZ (smul_add _ _ _)
  add_smul _ _ _ := SigmaInnerSpace.ext hg hZ (add_smul _ _ _)
  zero_smul _ := SigmaInnerSpace.ext hg hZ (zero_smul _ _)

noncomputable instance instInnerSigmaInnerSpace : Inner ℝ (SigmaInnerSpace hg hZ) :=
  ⟨fun x y ↦ ⟪x.val.1, (autoGramMatrix hg hZ).toEuclideanLin y.val.1⟫_ℝ⟩

noncomputable instance instNormedAddCommGroupSigmaInnerSpace :
    NormedAddCommGroup (SigmaInnerSpace hg hZ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ‖basisSynthesisMap hg hZ x.val.1‖
      map_zero' := by change ‖basisSynthesisMap hg hZ 0‖ = 0; simp
      add_le' := fun x y ↦ by
        change ‖basisSynthesisMap hg hZ (x.val.1 + y.val.1)‖ ≤ _
        rw [map_add]; exact norm_add_le _ _
      neg' := fun x ↦ by
        change ‖basisSynthesisMap hg hZ (-x.val.1)‖ = _
        rw [map_neg, norm_neg]
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have hπ0 : basisSynthesisMap hg hZ x.val.1 = 0 := norm_eq_zero.mp hx
        have hker : (autoGramMatrix hg hZ).toEuclideanLin x.val.1 = 0 :=
          (ker_basisSynthesisMap_eq_ker_autoGramMatrix hg hZ _).mp hπ0
        have hval0 : x.val.1 = 0 :=
          sigma_injective_on_sigmaRange hg hZ x.val.2 (Submodule.zero_mem _) (by simpa)
        exact SigmaInnerSpace.ext hg hZ (Subtype.ext hval0) }

noncomputable instance instInnerProductSpaceSigmaInnerSpace :
    InnerProductSpace ℝ (SigmaInnerSpace hg hZ) where
  norm_smul_le r x := by
    change ‖basisSynthesisMap hg hZ (r • x.val.1)‖ ≤ ‖r‖ * ‖basisSynthesisMap hg hZ x.val.1‖
    rw [map_smul, norm_smul]
  norm_sq_eq_re_inner x := by
    change ‖basisSynthesisMap hg hZ x.val.1‖ ^ 2 =
      RCLike.re ⟪x.val.1, (autoGramMatrix hg hZ).toEuclideanLin x.val.1⟫_ℝ
    rw [RCLike.re_to_real, norm_sq_basisSynthesisMap]
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    change ⟪y.val.1, (autoGramMatrix hg hZ).toEuclideanLin x.val.1⟫_ℝ =
      ⟪x.val.1, (autoGramMatrix hg hZ).toEuclideanLin y.val.1⟫_ℝ
    rw [← inner_toEuclideanLin_symm (autoGramMatrix_isHermitian hg hZ), real_inner_comm]
  add_left x y z := by
    change ⟪x.val.1 + y.val.1, (autoGramMatrix hg hZ).toEuclideanLin z.val.1⟫_ℝ = _
    exact inner_add_left _ _ _
  smul_left x y r := by
    change ⟪r • x.val.1, (autoGramMatrix hg hZ).toEuclideanLin y.val.1⟫_ℝ =
      r * ⟪x.val.1, (autoGramMatrix hg hZ).toEuclideanLin y.val.1⟫_ℝ
    exact real_inner_smul_left _ _ _

/-- Linear equivalence identifying `SigmaInnerSpace` with `sigmaRangeSubspace` as ℝ-modules. -/
noncomputable def SigmaInnerSpace.toSubspaceEquiv :
    SigmaInnerSpace hg hZ ≃ₗ[ℝ] sigmaRangeSubspace hg hZ where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical inclusion `SigmaInnerSpace →ₗ[ℝ] ℝ^{n₀ J}`. -/
noncomputable def SigmaInnerSpace.toEuclideanLin :
    SigmaInnerSpace hg hZ →ₗ[ℝ] EuclideanSpace ℝ (Fin n₀ × Fin J) :=
  (sigmaRangeSubspace hg hZ).subtype.comp (SigmaInnerSpace.toSubspaceEquiv hg hZ).toLinearMap

/-- Evaluation of `SigmaInnerSpace.toEuclideanLin`. -/
@[simp] theorem SigmaInnerSpace.toEuclideanLin_apply (x : SigmaInnerSpace hg hZ) :
    SigmaInnerSpace.toEuclideanLin hg hZ x = x.val.1 := by rfl

/-- Inner product formula on `SigmaInnerSpace`: `⟪x, y⟫_Σ = ⟪x, Σ y⟫_2`. -/
@[simp] theorem SigmaInnerSpace.inner_eq (x y : SigmaInnerSpace hg hZ) :
    ⟪x, y⟫_ℝ = ⟪x.val.1, (autoGramMatrix hg hZ).toEuclideanLin y.val.1⟫_ℝ := by rfl

/-- Squared norm formula on `SigmaInnerSpace`: `‖x‖_Σ² = ⟪x, Σ x⟫_2`. -/
theorem SigmaInnerSpace.norm_sq_eq (x : SigmaInnerSpace hg hZ) :
    ‖x‖ ^ 2 = ⟪x.val.1, (autoGramMatrix hg hZ).toEuclideanLin x.val.1⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, SigmaInnerSpace.inner_eq]

instance instFiniteDimensionalSigmaInnerSpace :
    FiniteDimensional ℝ (SigmaInnerSpace hg hZ) :=
  (SigmaInnerSpace.toSubspaceEquiv hg hZ).symm.finiteDimensional

noncomputable instance instCompleteSpaceSigmaInnerSpace :
    CompleteSpace (SigmaInnerSpace hg hZ) :=
  FiniteDimensional.completeSpace ℝ (SigmaInnerSpace hg hZ)

/-- The restricted synthesis map `π̃ : (N(Σ)^⊥, ⟨·,·⟩_Σ) →ₗᵢ[ℝ] AutoRKHS`, which is a linear
isometry onto `autoBasisSpan`. -/
noncomputable def tildePi : SigmaInnerSpace hg hZ →ₗᵢ[ℝ] AutoRKHS hg hZ where
  toLinearMap := (basisSynthesisMap hg hZ).toLinearMap.comp
    (SigmaInnerSpace.toEuclideanLin hg hZ)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖basisSynthesisMap hg hZ x.val.1‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sq_basisSynthesisMap, SigmaInnerSpace.norm_sq_eq]

/-- Evaluation of `tildePi`. -/
@[simp] theorem tildePi_apply (x : SigmaInnerSpace hg hZ) :
    tildePi hg hZ x = basisSynthesisMap hg hZ x.val.1 := by rfl

/-- `tildePi` is injective. -/
theorem tildePi_injective : Function.Injective (tildePi hg hZ) :=
  (tildePi hg hZ).injective

/-- The range of `tildePi` equals `autoBasisSpan`. -/
theorem tildePi_range_eq_autoBasisSpan :
    LinearMap.range (tildePi hg hZ).toLinearMap = autoBasisSpan hg hZ := by
  rw [← basisSynthesisMap_range_eq_autoBasisSpan]
  ext φ; simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.val.1, rfl⟩
  · rintro ⟨c, rfl⟩
    let p := (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin c
    have hp_mem : p ∈ sigmaRangeSubspace hg hZ := by
      rw [sigmaRangeSubspace_eq_range]
      exact ⟨(autoGramMatrix hg hZ).hermitianPseudoInverse.toEuclideanLin c, by
        simp [p, Matrix.hermitianRangeProj_def]⟩
    refine ⟨⟨⟨p, hp_mem⟩⟩, ?_⟩
    have hker : (autoGramMatrix hg hZ).toEuclideanLin (p - c) = 0 := by
      rw [map_sub]
      simp only [p, ← toEuclideanLin_mul_apply,
        Matrix.mul_hermitianRangeProj_eq (autoGramMatrix_isHermitian hg hZ), sub_self]
    have h0 := (ker_basisSynthesisMap_eq_ker_autoGramMatrix hg hZ _).mpr hker
    rwa [map_sub, sub_eq_zero] at h0

private lemma autoGramMatrix_apply_mem_sigmaRange (v : EuclideanSpace ℝ (Fin n₀ × Fin J)) :
    (autoGramMatrix hg hZ).toEuclideanLin v ∈ sigmaRangeSubspace hg hZ := by
  rw [sigmaRangeSubspace_eq_range]; exact ⟨v, rfl⟩

/-- The reduced operator `T̃ : (N(Σ)^⊥, ⟨·,·⟩_Σ) →L[ℝ] (N(Σ)^⊥, ⟨·,·⟩_2)`, `x ↦ Σ x`. -/
noncomputable def tildeT :
    SigmaInnerSpace hg hZ →L[ℝ] sigmaRangeSubspace hg hZ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ⟨(autoGramMatrix hg hZ).toEuclideanLin x.val.1,
        autoGramMatrix_apply_mem_sigmaRange hg hZ x.val.1⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.val.1 y.val.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x.val.1) }

/-- Evaluation of `tildeT`. -/
@[simp] theorem tildeT_apply (x : SigmaInnerSpace hg hZ) :
    (tildeT hg hZ x : EuclideanSpace ℝ (Fin n₀ × Fin J)) =
      (autoGramMatrix hg hZ).toEuclideanLin x.val.1 := by rfl

/-- Appendix A adjoint identity: `T̃^* y = y` for every `y ∈ N(Σ)^⊥`. -/
theorem tildeT_adjoint_eq_id (y : sigmaRangeSubspace hg hZ) :
    ((tildeT hg hZ).adjoint y).val = y := by
  apply Subtype.ext
  have hdiff_mem : ((tildeT hg hZ).adjoint y).val.1 - y.1 ∈ sigmaRangeSubspace hg hZ :=
    Submodule.sub_mem _ ((tildeT hg hZ).adjoint y).val.2 y.2
  have hinner : ∀ x : SigmaInnerSpace hg hZ,
      ⟪x.val.1, (autoGramMatrix hg hZ).toEuclideanLin
        (((tildeT hg hZ).adjoint y).val.1 - y.1)⟫_ℝ = 0 := by
    intro x
    have hadj := ContinuousLinearMap.adjoint_inner_right (tildeT hg hZ) x y
    change ⟪x.val.1, (autoGramMatrix hg hZ).toEuclideanLin ((tildeT hg hZ).adjoint y).val.1⟫_ℝ =
      ⟪(autoGramMatrix hg hZ).toEuclideanLin x.val.1, y.1⟫_ℝ at hadj
    rw [inner_toEuclideanLin_symm (autoGramMatrix_isHermitian hg hZ)] at hadj
    rw [map_sub, inner_sub_right, hadj, sub_self]
  by_contra hne
  have hpos := inner_sigma_pos_of_mem_sigmaRange hg hZ hdiff_mem (sub_ne_zero.mpr hne)
  have h0 := hinner ⟨⟨((tildeT hg hZ).adjoint y).val.1 - y.1, hdiff_mem⟩⟩
  linarith

/-- The range-projected observation vector `P_{N(Σ)^⊥} f` lies in `sigmaRangeSubspace`. -/
theorem projectedObs_mem_sigmaRange (f : Fin n₀ → Fin J → ℝ) :
    (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) ∈
      sigmaRangeSubspace hg hZ := by
  rw [sigmaRangeSubspace_eq_range, Matrix.hermitianRangeProj_def, toEuclideanLin_mul_apply]
  exact ⟨_, rfl⟩

/-- Appendix A Krylov equalities: both `K_l(T̃^* T̃, T̃^* P f)` and `K_l(T̃ T̃^*, P f)` coincide
with `coeffKrylovSubspace`. -/
theorem tildeT_krylov_eq (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    let pf : sigmaRangeSubspace hg hZ :=
      ⟨(autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f),
        projectedObs_mem_sigmaRange hg hZ f⟩
    (Module.End.krylovSubspace (((tildeT hg hZ).adjoint.comp (tildeT hg hZ)).toLinearMap)
        ((tildeT hg hZ).adjoint pf) l).map (SigmaInnerSpace.toEuclideanLin hg hZ) =
      coeffKrylovSubspace hg hZ f l ∧
    (Module.End.krylovSubspace (((tildeT hg hZ).comp (tildeT hg hZ).adjoint).toLinearMap)
        pf l).map (sigmaRangeSubspace hg hZ).subtype =
      coeffKrylovSubspace hg hZ f l := by
  intro pf
  have hpow1 : ∀ i : ℕ,
      (SigmaInnerSpace.toEuclideanLin hg hZ)
        (((((tildeT hg hZ).adjoint.comp (tildeT hg hZ)).toLinearMap : Module.End ℝ _) ^ i)
          ((tildeT hg hZ).adjoint pf)) =
      (((autoGramMatrix hg hZ).toEuclideanLin : Module.End ℝ _) ^ i) pf.1 := by
    intro i; induction i with
    | zero =>
      simp only [pow_zero, one_apply_eq_self, SigmaInnerSpace.toEuclideanLin_apply]
      exact congrArg Subtype.val (tildeT_adjoint_eq_id hg hZ pf)
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      change ((tildeT hg hZ).adjoint (tildeT hg hZ _)).val.1 = _
      rw [tildeT_adjoint_eq_id]; rfl
  have hpow2 : ∀ i : ℕ,
      ((sigmaRangeSubspace hg hZ).subtype)
        (((((tildeT hg hZ).comp (tildeT hg hZ).adjoint).toLinearMap : Module.End ℝ _) ^ i) pf) =
      (((autoGramMatrix hg hZ).toEuclideanLin : Module.End ℝ _) ^ i) pf.1 := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      change (tildeT hg hZ ((tildeT hg hZ).adjoint _)).1 = _
      rw [tildeT_apply, tildeT_adjoint_eq_id]; rfl
  rw [coeffKrylovSubspace_eq_krylovSubspace]
  constructor
  · rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (hpow1 i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, hpow1 i⟩
  · rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def, Submodule.map_span]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (hpow2 i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, hpow2 i⟩

/-! ### 4. Conjugate Gradient Iterates and Theorem 2 (`prop:representorIR`) -/

private noncomputable def sigmaEndo :
    Module.End ℝ (SigmaInnerSpace hg hZ) where
  toFun x := ⟨⟨(autoGramMatrix hg hZ).toEuclideanLin x.val.1,
    autoGramMatrix_apply_mem_sigmaRange hg hZ x.val.1⟩⟩
  map_add' x y := SigmaInnerSpace.ext hg hZ (Subtype.ext (map_add _ x.val.1 y.val.1))
  map_smul' r x := SigmaInnerSpace.ext hg hZ (Subtype.ext (map_smul _ r x.val.1))

private lemma sigmaEndo_symm (x y : SigmaInnerSpace hg hZ) :
    ⟪sigmaEndo hg hZ x, y⟫_ℝ = ⟪x, sigmaEndo hg hZ y⟫_ℝ := by
  simp only [SigmaInnerSpace.inner_eq, sigmaEndo, LinearMap.coe_mk, AddHom.coe_mk]
  exact inner_toEuclideanLin_symm (autoGramMatrix_isHermitian hg hZ) _ _

private lemma sigmaEndo_posDef (x : SigmaInnerSpace hg hZ) (hx : x ≠ 0) :
    0 < ⟪x, sigmaEndo hg hZ x⟫_ℝ := by
  simp only [SigmaInnerSpace.inner_eq, sigmaEndo, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← inner_toEuclideanLin_symm (autoGramMatrix_isHermitian hg hZ)]
  have hne : (autoGramMatrix hg hZ).toEuclideanLin x.val.1 ≠ 0 := by
    intro h0
    have hval := sigma_injective_on_sigmaRange hg hZ x.val.2 (Submodule.zero_mem _) (by simpa)
    exact hx (SigmaInnerSpace.ext hg hZ (Subtype.ext hval))
  exact real_inner_self_pos.mpr hne

private lemma sigmaEndo_krylov_map (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    let b' : SigmaInnerSpace hg hZ :=
      ⟨⟨(autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f),
        projectedObs_mem_sigmaRange hg hZ f⟩⟩
    ((sigmaEndo hg hZ).krylovSubspace b' l).map (SigmaInnerSpace.toEuclideanLin hg hZ) =
      coeffKrylovSubspace hg hZ f l := by
  intro b'
  have hpow : ∀ i : ℕ,
      SigmaInnerSpace.toEuclideanLin hg hZ (((sigmaEndo hg hZ) ^ i) b') =
        (((autoGramMatrix hg hZ).toEuclideanLin : Module.End ℝ _) ^ i) b'.val.1 := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl
  rw [coeffKrylovSubspace_eq_krylovSubspace, Module.End.krylovSubspace_def,
    Module.End.krylovSubspace_def, Submodule.map_span]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (hpow i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, hpow i⟩

/-- Canonical `l`-th CG coefficient iterate `c_l ∈ K_l ⊂ ℝ^{n₀ J}`. -/
noncomputable def cgCoeffIterate (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    EuclideanSpace ℝ (Fin n₀ × Fin J) :=
  let b' : SigmaInnerSpace hg hZ :=
    ⟨⟨(autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f),
      projectedObs_mem_sigmaRange hg hZ f⟩⟩
  (abstractCGState (sigmaEndo hg hZ) b' l).1.val.1

/-- Canonical `l`-th CG function iterate `φ_l = π(c_l) ∈ H_l ⊂ AutoRKHS`. -/
noncomputable def cgIterate (f : Fin n₀ → Fin J → ℝ) (l : ℕ) : AutoRKHS hg hZ :=
  basisSynthesisMap hg hZ (cgCoeffIterate hg hZ f l)

/-- Definitional expansion of `cgIterate`. -/
theorem cgIterate_def (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    cgIterate hg hZ f l = basisSynthesisMap hg hZ (cgCoeffIterate hg hZ f l) := by rfl

private lemma coeffKrylovSubspace_le_sigmaRange (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    coeffKrylovSubspace hg hZ f l ≤ sigmaRangeSubspace hg hZ := by
  rw [← sigmaEndo_krylov_map hg hZ f l]
  rintro _ ⟨x, -, rfl⟩
  exact x.val.2

private lemma cgCoeffIterate_mem (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    cgCoeffIterate hg hZ f l ∈ coeffKrylovSubspace hg hZ f l := by
  rw [← sigmaEndo_krylov_map hg hZ f l]
  exact ⟨_, (abstractCG_invariants (sigmaEndo_symm hg hZ) (sigmaEndo_posDef hg hZ) _ l).2.1, rfl⟩

private lemma cgCoeffIterate_orth (f : Fin n₀ → Fin J → ℝ) (l : ℕ)
    {w : EuclideanSpace ℝ (Fin n₀ × Fin J)} (hw : w ∈ coeffKrylovSubspace hg hZ f l) :
    ⟪(autoGramMatrix hg hZ).toEuclideanLin w,
      (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) -
        (autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l)⟫_ℝ = 0 := by
  rw [← sigmaEndo_krylov_map hg hZ f l] at hw
  rcases hw with ⟨x, hx, rfl⟩
  have hinv := abstractCG_invariants (sigmaEndo_symm hg hZ) (sigmaEndo_posDef hg hZ)
    ⟨⟨(autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f),
      projectedObs_mem_sigmaRange hg hZ f⟩⟩ l
  have horth := hinv.2.2.2.1 x hx
  rw [hinv.1] at horth
  change ⟪(autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) -
      (autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l),
    (autoGramMatrix hg hZ).toEuclideanLin x.val.1⟫_ℝ = 0 at horth
  rw [real_inner_comm] at horth
  exact horth

private lemma cgCoeffIterate_sq_dist (f : Fin n₀ → Fin J → ℝ) (l : ℕ)
    {c : EuclideanSpace ℝ (Fin n₀ × Fin J)} (hc : c ∈ coeffKrylovSubspace hg hZ f l) :
    ‖(autoGramMatrix hg hZ).toEuclideanLin c -
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 =
      ‖(autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ^ 2 +
        ‖(autoGramMatrix hg hZ).toEuclideanLin (c - cgCoeffIterate hg hZ f l)‖ ^ 2 := by
  have hsplit : (autoGramMatrix hg hZ).toEuclideanLin c -
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) =
      ((autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)) +
        (autoGramMatrix hg hZ).toEuclideanLin (c - cgCoeffIterate hg hZ f l) := by
    rw [map_sub]; abel
  have horth := cgCoeffIterate_orth hg hZ f l
    (Submodule.sub_mem _ hc (cgCoeffIterate_mem hg hZ f l))
  have horth' : ⟪(autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) -
        (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f),
      (autoGramMatrix hg hZ).toEuclideanLin (c - cgCoeffIterate hg hZ f l)⟫_ℝ = 0 := by
    have hsub : (autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) =
        -((autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) -
          (autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l)) := by abel
    rw [real_inner_comm, hsub, inner_neg_right, horth, neg_zero]
  rw [hsplit, norm_add_sq_real, horth']; ring

/-- Theorem 2 (`prop:representorIR`): at each iteration `l`, there exist unique minimizers
`φ_l ∈ H_l` and `c_l ∈ K_l` (realized by `cgIterate` and `cgCoeffIterate`) satisfying
`φ_l = π(c_l)` and minimizing both the original and projected least-squares residuals. -/
theorem conjugate_gradient_solutions (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    (∃! φ_l : AutoRKHS hg hZ, φ_l ∈ rkhsKrylovSubspace hg hZ f l ∧
      (∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
        ‖evalForwardCLM hg hZ φ_l - obsVec f‖ ≤ ‖evalForwardCLM hg hZ φ - obsVec f‖) ∧
      (∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
        ‖evalForwardCLM hg hZ φ_l -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ≤
          ‖evalForwardCLM hg hZ φ -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖)) ∧
    (∃! c_l : EuclideanSpace ℝ (Fin n₀ × Fin J), c_l ∈ coeffKrylovSubspace hg hZ f l ∧
      (∀ c ∈ coeffKrylovSubspace hg hZ f l,
        ‖(autoGramMatrix hg hZ).toEuclideanLin c_l - obsVec f‖ ≤
          ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖) ∧
      (∀ c ∈ coeffKrylovSubspace hg hZ f l,
        ‖(autoGramMatrix hg hZ).toEuclideanLin c_l -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ≤
          ‖(autoGramMatrix hg hZ).toEuclideanLin c -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖)) ∧
    (cgIterate hg hZ f l ∈ rkhsKrylovSubspace hg hZ f l ∧
      cgCoeffIterate hg hZ f l ∈ coeffKrylovSubspace hg hZ f l ∧
      cgIterate hg hZ f l = basisSynthesisMap hg hZ (cgCoeffIterate hg hZ f l) ∧
      (∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
        ‖evalForwardCLM hg hZ (cgIterate hg hZ f l) - obsVec f‖ ≤
          ‖evalForwardCLM hg hZ φ - obsVec f‖) ∧
      (∀ c ∈ coeffKrylovSubspace hg hZ f l,
        ‖(autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) - obsVec f‖ ≤
          ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖)) := by
  have hc_mem := cgCoeffIterate_mem hg hZ f l
  have hφ_mem : cgIterate hg hZ f l ∈ rkhsKrylovSubspace hg hZ f l := by
    rw [rkhsKrylovSubspace_eq_map_coeffKrylovSubspace, cgIterate_def]
    exact ⟨cgCoeffIterate hg hZ f l, hc_mem, rfl⟩
  have hc_min_proj : ∀ c ∈ coeffKrylovSubspace hg hZ f l,
      ‖(autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ := by
    intro c hc
    have hsq := cgCoeffIterate_sq_dist hg hZ f l hc
    have hnn := sq_nonneg ‖(autoGramMatrix hg hZ).toEuclideanLin (c - cgCoeffIterate hg hZ f l)‖
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hc_min : ∀ c ∈ coeffKrylovSubspace hg hZ f l,
      ‖(autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) - obsVec f‖ ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c - obsVec f‖ := by
    intro c hc
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [projected_ls_pythagoras_gram, projected_ls_pythagoras_gram]
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hc_min_proj c hc)
    linarith
  have hφ_min_proj : ∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
      ‖evalForwardCLM hg hZ (cgIterate hg hZ f l) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ≤
        ‖evalForwardCLM hg hZ φ -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ := by
    intro φ hφ
    rw [rkhsKrylovSubspace_eq_map_coeffKrylovSubspace] at hφ
    rcases hφ with ⟨c, hc, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, cgIterate_def, evalForwardCLM_comp_basisSynthesisMap]
    exact hc_min_proj c hc
  have hφ_min : ∀ φ ∈ rkhsKrylovSubspace hg hZ f l,
      ‖evalForwardCLM hg hZ (cgIterate hg hZ f l) - obsVec f‖ ≤
        ‖evalForwardCLM hg hZ φ - obsVec f‖ := by
    intro φ hφ
    rw [rkhsKrylovSubspace_eq_map_coeffKrylovSubspace] at hφ
    rcases hφ with ⟨c, hc, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, cgIterate_def, evalForwardCLM_comp_basisSynthesisMap]
    exact hc_min c hc
  have hc_uniq : ∀ c, c ∈ coeffKrylovSubspace hg hZ f l →
      (∀ c' ∈ coeffKrylovSubspace hg hZ f l,
        ‖(autoGramMatrix hg hZ).toEuclideanLin c -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ≤
          ‖(autoGramMatrix hg hZ).toEuclideanLin c' -
            (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖) →
      c = cgCoeffIterate hg hZ f l := by
    intro c hc hmin
    have hsq := cgCoeffIterate_sq_dist hg hZ f l hc
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (hmin (cgCoeffIterate hg hZ f l) hc_mem)
    have hnn := sq_nonneg ‖(autoGramMatrix hg hZ).toEuclideanLin (c - cgCoeffIterate hg hZ f l)‖
    have h0 : (autoGramMatrix hg hZ).toEuclideanLin (c - cgCoeffIterate hg hZ f l) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    rw [map_sub, sub_eq_zero] at h0
    exact sigma_injective_on_sigmaRange hg hZ
      (coeffKrylovSubspace_le_sigmaRange hg hZ f l hc)
      (coeffKrylovSubspace_le_sigmaRange hg hZ f l hc_mem) h0
  refine ⟨⟨cgIterate hg hZ f l, ⟨hφ_mem, hφ_min, hφ_min_proj⟩, ?_⟩,
    ⟨cgCoeffIterate hg hZ f l, ⟨hc_mem, hc_min, hc_min_proj⟩, fun c ⟨hc, _, hmp⟩ ↦
      hc_uniq c hc hmp⟩,
    ⟨hφ_mem, hc_mem, rfl, hφ_min, hc_min⟩⟩
  rintro φ ⟨hφ, _, hmp⟩
  rw [rkhsKrylovSubspace_eq_map_coeffKrylovSubspace] at hφ
  rcases hφ with ⟨c, hc, rfl⟩
  have hce : c = cgCoeffIterate hg hZ f l := hc_uniq c hc fun c' hc' ↦ by
    have h := hmp (basisSynthesisMap hg hZ c') (by
      rw [rkhsKrylovSubspace_eq_map_coeffKrylovSubspace]; exact ⟨c', hc', rfl⟩)
    simp only [ContinuousLinearMap.coe_coe, evalForwardCLM_comp_basisSynthesisMap] at h
    exact h
  rw [hce, cgIterate_def]; rfl

/-- Every CG coefficient iterate lies in `N(Σ)^⊥`. -/
theorem cgCoeffIterate_mem_sigmaRange (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    cgCoeffIterate hg hZ f l ∈ sigmaRangeSubspace hg hZ :=
  coeffKrylovSubspace_le_sigmaRange hg hZ f l (cgCoeffIterate_mem hg hZ f l)

/-- Residual identity: `T φ_l - f = Σ c_l - f`. -/
theorem cgIterate_residual_eq (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    evalForwardCLM hg hZ (cgIterate hg hZ f l) - obsVec f =
      (autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) - obsVec f := by
  rw [cgIterate_def, evalForwardCLM_comp_basisSynthesisMap]

/-- Squared RKHS norm of the `l`-th CG iterate equals the `Σ`-norm squared of `c_l`. -/
theorem cgIterate_norm_sq_eq_sigmaNorm (f : Fin n₀ → Fin J → ℝ) (l : ℕ) :
    ‖cgIterate hg hZ f l‖ ^ 2 =
      ⟪cgCoeffIterate hg hZ f l,
        (autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l)⟫_ℝ := by
  rw [cgIterate_def, norm_sq_basisSynthesisMap]

/-- Monotonicity of the CG iterate RKHS norms: `l ↦ ‖φ_l‖_{H_{Ḡ}}` is nondecreasing. -/
theorem cgIterate_norm_mono (f : Fin n₀ → Fin J → ℝ) :
    Monotone fun l ↦ ‖cgIterate hg hZ f l‖ := by
  intro l₁ l₂ hle
  let b' : SigmaInnerSpace hg hZ :=
    ⟨⟨(autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f),
      projectedObs_mem_sigmaRange hg hZ f⟩⟩
  have h1 : ‖cgIterate hg hZ f l₁‖ = ‖(abstractCGState (sigmaEndo hg hZ) b' l₁).1‖ := by
    simpa [cgIterate_def, cgCoeffIterate, tildePi_apply] using
      (tildePi hg hZ).norm_map (abstractCGState (sigmaEndo hg hZ) b' l₁).1
  have h2 : ‖cgIterate hg hZ f l₂‖ = ‖(abstractCGState (sigmaEndo hg hZ) b' l₂).1‖ := by
    simpa [cgIterate_def, cgCoeffIterate, tildePi_apply] using
      (tildePi hg hZ).norm_map (abstractCGState (sigmaEndo hg hZ) b' l₂).1
  dsimp only
  rw [h1, h2]
  exact abstractCG_norm_mono (sigmaEndo_symm hg hZ) (sigmaEndo_posDef hg hZ) b' hle

/-- Antitonicity of the CG residual norms: `l ↦ ‖T φ_l - f‖₂` is nonincreasing. -/
theorem cgIterate_residual_antitone (f : Fin n₀ → Fin J → ℝ) :
    Antitone fun l ↦ ‖evalForwardCLM hg hZ (cgIterate hg hZ f l) - obsVec f‖ := by
  intro l₁ l₂ hle
  have hmem₁ := (conjugate_gradient_solutions hg hZ f l₁).2.2.1
  have hmin₂ := (conjugate_gradient_solutions hg hZ f l₂).2.2.2.2.2.1
  have hsub : rkhsKrylovSubspace hg hZ f l₁ ≤ rkhsKrylovSubspace hg hZ f l₂ := by
    rw [rkhsKrylovSubspace_def, rkhsKrylovSubspace_def]
    exact Module.End.krylovSubspace_mono _ _ hle
  exact hmin₂ _ (hsub hmem₁)

/-- Whenever `c̃ = Σ⁺ f` lies in `K_l`, the `l`-th CG iterate already attains `c̃` and `φ̃`. -/
theorem cgCoeffIterate_eq_minNormLSECoeff_of_mem (f : Fin n₀ → Fin J → ℝ) {l : ℕ}
    (hmem : minNormLSECoeff hg hZ f ∈ coeffKrylovSubspace hg hZ f l) :
    cgCoeffIterate hg hZ f l = minNormLSECoeff hg hZ f ∧
      cgIterate hg hZ f l = minNormLSE hg hZ f := by
  obtain ⟨_, ⟨c_star, _, huniq⟩, _, hc_mem, _, _, hc_min⟩ := conjugate_gradient_solutions hg hZ f l
  have hSigma_c_tilde : (autoGramMatrix hg hZ).toEuclideanLin (minNormLSECoeff hg hZ f) =
      (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f) := by
    rw [minNormLSECoeff_def, ← toEuclideanLin_mul_apply, Matrix.hermitianRangeProj_def]
  have hproj_min : ∀ c' ∈ coeffKrylovSubspace hg hZ f l,
      ‖(autoGramMatrix hg hZ).toEuclideanLin (minNormLSECoeff hg hZ f) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c' -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ := fun c' _ ↦ by
    rw [hSigma_c_tilde, sub_self, norm_zero]; exact norm_nonneg _
  have hobs_min : ∀ c' ∈ coeffKrylovSubspace hg hZ f l,
      ‖(autoGramMatrix hg hZ).toEuclideanLin (minNormLSECoeff hg hZ f) - obsVec f‖ ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c' - obsVec f‖ := fun c' hc' ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [projected_ls_pythagoras_gram, projected_ls_pythagoras_gram, hSigma_c_tilde, sub_self,
      norm_zero]
    linarith [sq_nonneg ‖(autoGramMatrix hg hZ).toEuclideanLin c' -
      (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖]
  have hc_proj : ∀ c' ∈ coeffKrylovSubspace hg hZ f l,
      ‖(autoGramMatrix hg hZ).toEuclideanLin (cgCoeffIterate hg hZ f l) -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ ≤
        ‖(autoGramMatrix hg hZ).toEuclideanLin c' -
          (autoGramMatrix hg hZ).hermitianRangeProj.toEuclideanLin (obsVec f)‖ := fun c' hc' ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 := projected_ls_pythagoras_gram hg hZ f (cgCoeffIterate hg hZ f l)
    have h2 := projected_ls_pythagoras_gram hg hZ f c'
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hc_min c' hc')
    linarith
  have heq1 := huniq (cgCoeffIterate hg hZ f l) ⟨hc_mem, hc_min, hc_proj⟩
  have heq2 := huniq (minNormLSECoeff hg hZ f) ⟨hmem, hobs_min, hproj_min⟩
  have hceq : cgCoeffIterate hg hZ f l = minNormLSECoeff hg hZ f := heq1.trans heq2.symm
  exact ⟨hceq, by rw [cgIterate_def, minNormLSE_def, hceq]⟩

end Papers.arxiv_2507_11944
