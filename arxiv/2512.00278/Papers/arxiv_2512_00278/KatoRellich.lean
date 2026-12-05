module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluyinka Lindblad, Ezra Guerrero, "Simple
   Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model", arXiv:2512.00278 (v1),
   https://arxiv.org/abs/2512.00278v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00278.Defs
public import Papers.arxiv_2512_00278.KatoIntertwiner

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Kato–Rellich Theorem for Analytic Normal, Hermitian, and Real-Symmetric Families

This module proves the global real-analytic Kato–Rellich diagonalization theorem on $\mathbb{R}$
for arbitrary real-analytic one-parameter families of complex normal matrices, complex Hermitian
matrices, real symmetric matrices, and self-adjoint endomorphisms on finite-dimensional complex
inner product spaces, together with specializations to linear matrix pencils $H_t(A, B) = A + tB$.

## Main declarations

- `Papers.arxiv_2512_00278.exists_analytic_orthonormal_eigenbasis_normal`: global real-analytic
  eigenvalues `ℝ → ℂ` and `ℂ`-orthonormal eigenbasis for any real-analytic family of normal
  matrices `A : ℝ → Matrix n n ℂ` (Lemma 2.1).
- `Papers.arxiv_2512_00278.exists_analytic_orthonormal_eigenbasis_hermitian_family`,
  `Papers.arxiv_2512_00278.exists_analytic_orthonormal_eigenbasis_hermitian`: global real-analytic
  real eigenvalues and `ℂ`-orthonormal eigenbasis for real-analytic Hermitian families and pencils.
- `Papers.arxiv_2512_00278.exists_analytic_orthonormal_eigenbasis_real_family`,
  `Papers.arxiv_2512_00278.exists_analytic_orthonormal_eigenbasis_real`: global real-analytic
  real eigenvalues and `ℝ`-orthonormal eigenbasis for real-analytic symmetric families and pencils.
- `Papers.arxiv_2512_00278.exists_analytic_orthonormal_eigenbasis_subspace_family`,
  `Papers.arxiv_2512_00278.exists_analytic_orthonormal_eigenbasis_subspace`: global real-analytic
  real eigenvalues and `ℂ`-orthonormal eigenbasis for self-adjoint endomorphism families and
  pencils.

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 2.1, Lemma 2.1:
    `exists_analytic_orthonormal_eigenbasis_normal`,
    `exists_analytic_orthonormal_eigenbasis_hermitian_family`,
    `exists_analytic_orthonormal_eigenbasis_real_family`,
    `exists_analytic_orthonormal_eigenbasis_subspace_family`, and pencil corollaries.

## Formalization Notes

None.
-/

noncomputable section

open Complex Filter Function Set Topology
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2512_00278

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private abbrev toEuc {𝕜 n : Type*} (v : n → 𝕜) : EuclideanSpace 𝕜 n :=
  WithLp.toLp 2 v

private lemma analyticAt_euclideanSpace {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {f : ℝ → n → 𝕜} {p : ℝ} (hf : ∀ i, AnalyticAt ℝ (fun t ↦ f t i) p) :
    AnalyticAt ℝ (fun t ↦ toEuc (f t)) p := by
  classical
  rw [show (fun t ↦ toEuc (f t)) = fun t ↦ ∑ i : n, f t i • EuclideanSpace.single i (1 : 𝕜) by
    funext t; ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ (hf i).smul analyticAt_const

private def toC {n : Type*} (y : EuclideanSpace ℝ n) : EuclideanSpace ℂ n :=
  toEuc fun a ↦ (y.ofLp a : ℂ)

private lemma toC_inner {n : Type*} [Fintype n] (y₁ y₂ : EuclideanSpace ℝ n) :
    ⟪toC y₁, toC y₂⟫_ℂ = ((⟪y₁, y₂⟫_ℝ : ℝ) : ℂ) := by
  simp [toC, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma eq_sum_inner_of_orthonormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E} (hv : Orthonormal ℂ v)
    (hspan : Submodule.span ℂ (Set.range v) = ⊤) (y : E) :
    y = ∑ p : ι, ⟪v p, y⟫_ℂ • v p := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (hspan ▸ Submodule.mem_top : y ∈ Submodule.span ℂ (Set.range v))
  rw [← hc]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (· • v p) ?_
  rw [inner_sum]
  symm
  refine (Finset.sum_eq_single p (fun q _ hqp ↦ ?_) (fun h ↦ absurd (Finset.mem_univ p) h)).trans ?_
  · rw [inner_smul_right, hv.2 hqp.symm, mul_zero]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv.1 p]
    norm_num

private lemma exists_orthonormal_range_basis {d : ℕ} (P : Mat d) :
    ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ (Fin d)),
      Orthonormal ℂ v ∧ (∀ l, v l ∈ LinearMap.range P.toEuclideanLin) ∧
      Submodule.span ℂ (Set.range v) = LinearMap.range P.toEuclideanLin ∧
      ((∀ a b, (P a b).im = 0) → ∀ l a, ((v l).ofLp a).im = 0) := by
  classical
  by_cases hreal : ∀ a b, (P a b).im = 0
  · let Pr : Matrix (Fin d) (Fin d) ℝ := P.map Complex.re
    let Wr : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range Pr.toEuclideanLin
    let br := stdOrthonormalBasis ℝ Wr
    let v := fun l ↦ toC (br l).1
    have hP_toC : ∀ y, P.toEuclideanLin (toC y) = toC (Pr.toEuclideanLin y) := fun y ↦ by
      ext a; simp [toC, Pr, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Complex.ext_iff, hreal]
    have hv_mem : ∀ l, v l ∈ LinearMap.range P.toEuclideanLin := fun l ↦ by
      obtain ⟨w, hw⟩ := (br l).2; exact ⟨toC w, (hP_toC w).trans (congrArg toC hw)⟩
    refine ⟨Module.finrank ℝ Wr, v, ⟨fun l ↦ by
        have h1 : ‖v l‖ ^ 2 = ⟪(br l).1, (br l).1⟫_ℝ := by
          have hre := congrArg Complex.re (toC_inner (br l).1 (br l).1)
          rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_re] at hre
          have hre' : ((‖v l‖ ^ 2 : ℝ) : ℂ).re = ⟪(br l).1, (br l).1⟫_ℝ := by
            simpa [v] using hre
          simpa only [Complex.ofReal_re] using hre'
        rw [real_inner_self_eq_norm_sq,
          show ‖(br l).1‖ = 1 by rw [Submodule.norm_coe]; exact br.orthonormal.1 l, one_pow] at h1
        nlinarith [norm_nonneg (v l)], fun l₁ l₂ hne ↦ by
        simp only [v, toC_inner, Complex.ofReal_eq_zero]; exact br.orthonormal.2 hne⟩,
      hv_mem, le_antisymm (Submodule.span_le.mpr <| by rintro _ ⟨l, rfl⟩; exact hv_mem l) ?_,
      fun _ l a ↦ by simp [v, toC]⟩
    rintro _ ⟨x, rfl⟩
    have hspan : ∀ y, toC (Pr.toEuclideanLin y) ∈ Submodule.span ℂ (Set.range v) := fun y ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (by
        rw [br.toBasis.span_eq]; exact Submodule.mem_top :
          (⟨Pr.toEuclideanLin y, ⟨y, rfl⟩⟩ : Wr) ∈ _)
      rw [show toC (Pr.toEuclideanLin y) = ∑ l, (c l : ℂ) • v l by ext a; simpa [v, toC,
        Finset.sum_apply, Complex.real_smul] using
        (congrArg (fun z : Wr ↦ ((z.1.ofLp a : ℝ) : ℂ)) hc).symm]
      exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    rw [show x = toC (toEuc fun a ↦ (x.ofLp a).re) + Complex.I • toC (toEuc fun a ↦ (x.ofLp a).im)
      by ext a; simp only [toC, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm Complex.I]; exact (Complex.re_add_im _).symm,
      map_add, map_smul, hP_toC _, hP_toC _]
    exact Submodule.add_mem _ (hspan _) (Submodule.smul_mem _ _ (hspan _))
  · let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := LinearMap.range P.toEuclideanLin
    let b := stdOrthonormalBasis ℂ W; refine ⟨Module.finrank ℂ W, fun l ↦ (b l).1,
      ⟨fun l ↦ b.orthonormal.1 l, fun l₁ l₂ hne ↦ b.orthonormal.2 hne⟩, fun l ↦ (b l).2, ?_,
      fun hr ↦ (hreal hr).elim⟩
    have hmap := congrArg (Submodule.map W.subtype) b.toBasis.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hmap

private lemma exists_analytic_decomp_frames {d : ℕ} (hd : 1 ≤ d) {H : ℝ → Mat d}
    (hH_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ H t a b) Set.univ)
    (hH_herm : ∀ t : ℝ, (H t).IsHermitian) :
    ∃ (D : SpectralDecomp H Set.univ) (m : Fin D.k → ℕ)
      (ψ : ∀ j : Fin D.k, Fin (m j) → ℝ → EuclideanSpace ℂ (Fin d)),
      Nonempty (Fin d ≃ Σ j : Fin D.k, Fin (m j)) ∧
      (∀ j l a, AnalyticOnNhd ℝ (fun t ↦ (ψ j l t).ofLp a) Set.univ) ∧
      (∀ j t, Orthonormal ℂ (fun l ↦ ψ j l t)) ∧
      (∀ j l t, ψ j l t ∈ LinearMap.range (D.P j t).toEuclideanLin) ∧
      (∀ t : ℝ, Submodule.span ℂ (Set.range fun p : Σ j : Fin D.k, Fin (m j) ↦ ψ p.1 p.2 t) = ⊤) ∧
      (∀ {t : ℝ} {j₁ j₂ : Fin D.k} {w₁ w₂ : EuclideanSpace ℂ (Fin d)},
        j₁ ≠ j₂ → w₁ ∈ LinearMap.range (D.P j₁ t).toEuclideanLin →
        w₂ ∈ LinearMap.range (D.P j₂ t).toEuclideanLin → ⟪w₁, w₂⟫_ℂ = 0) ∧
      ((∀ t a b, (H t a b).im = 0) → ∀ j l t a, ((ψ j l t).ofLp a).im = 0) := by
  classical
  obtain ⟨D⟩ := exists_global_spectralDecomp hd hH_an hH_herm
  choose U V hU_an hrel hU_real using fun j : Fin D.k ↦
    exists_global_kato_intertwiner (d := d) (D.P_an j) (fun t ↦ D.idem j t trivial)
  choose m v₀ hv₀_orth hv₀_mem hv₀_span hv₀_real using fun j : Fin D.k ↦
    exists_orthonormal_range_basis (D.P j 0)
  have horth_range : ∀ {t : ℝ} {j₁ j₂ : Fin D.k} {w₁ w₂ : EuclideanSpace ℂ (Fin d)},
      j₁ ≠ j₂ → w₁ ∈ LinearMap.range (D.P j₁ t).toEuclideanLin →
      w₂ ∈ LinearMap.range (D.P j₂ t).toEuclideanLin → ⟪w₁, w₂⟫_ℂ = 0 := by
    rintro t j₁ j₂ _ _ hne ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.star_mulVec]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec (star y₁.ofLp ᵥ* (D.P j₁ t)ᴴ) (D.P j₂ t) y₂.ofLp,
      Matrix.vecMul_vecMul, (D.herm j₁ t trivial).eq, D.orth j₁ j₂ hne t trivial]
    simp
  let all_v₀ : (Σ j : Fin D.k, Fin (m j)) → EuclideanSpace ℂ (Fin d) := fun p ↦ v₀ p.1 p.2
  have hall_v₀_orth : Orthonormal ℂ all_v₀ := ⟨fun p ↦ (hv₀_orth p.1).1 p.2, fun p₁ p₂ hne ↦ by
    by_cases hj : p₁.1 = p₂.1
    · rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩; dsimp only at hj; subst hj
      exact (hv₀_orth j₁).2 fun hl ↦ hne (congrArg _ hl)
    · exact horth_range hj (hv₀_mem p₁.1 p₁.2) (hv₀_mem p₂.1 p₂.2)⟩
  have hall_v₀_span : Submodule.span ℂ (Set.range all_v₀) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [show x = ∑ j : Fin D.k, (D.P j 0).toEuclideanLin x by
      simpa using (congrArg (·.toEuclideanLin x) (D.sum_one 0 trivial)).symm]
    refine Submodule.sum_mem _ fun j _ ↦ (Submodule.span_le (s := Set.range (v₀ j))).mpr
        (by rintro _ ⟨l, rfl⟩; exact Submodule.subset_span ⟨Sigma.mk j l, rfl⟩) ?_
    rw [hv₀_span j]; exact LinearMap.mem_range_self _ x
  let eIdx : Fin d ≃ Σ j : Fin D.k, Fin (m j) := (Fintype.equivFinOfCardEq (by
    simpa [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis
      (Module.Basis.mk hall_v₀_orth.linearIndependent hall_v₀_span.ge)).symm)).symm
  let x : ∀ j : Fin D.k, Fin (m j) → ℝ → Fin d → ℂ := fun j l t ↦ U j t *ᵥ (v₀ j l).ofLp
  let ψ : ∀ j : Fin D.k, Fin (m j) → ℝ → EuclideanSpace ℂ (Fin d) :=
    fun j l t ↦ InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ toEuc (x j i t)) l
  have hx_li : ∀ (j : Fin D.k) (t : ℝ), LinearIndependent ℂ (fun i ↦ toEuc (x j i t)) := by
    intro j t
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hc' : (U j t) *ᵥ (∑ l, c l • v₀ j l).ofLp = 0 := by
      ext a
      have ha := congrArg (fun z : EuclideanSpace ℂ (Fin d) ↦ z.ofLp a) hc
      simpa [x, toEuc, Finset.sum_apply, Matrix.mulVec_sum, Matrix.mulVec_smul] using ha
    have hvu : ∑ l, c l • v₀ j l = 0 := by
      ext a
      have h1 : V j t *ᵥ (U j t *ᵥ (∑ l, c l • v₀ j l).ofLp) = 0 := by
        rw [hc', Matrix.mulVec_zero]
      have h2 := congrFun h1 a
      rw [Matrix.mulVec_mulVec, (hrel j t).2.1, Matrix.one_mulVec] at h2
      simpa [Finset.sum_apply] using h2
    exact Fintype.linearIndependent_iff.mp (hv₀_orth j).linearIndependent c hvu i
  have hψ_spec : ∀ j : Fin D.k,
      (∀ l a, AnalyticOnNhd ℝ (fun t ↦ (ψ j l t).ofLp a) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℂ (fun l ↦ ψ j l t)) ∧
      (∀ t : ℝ, Submodule.span ℂ (Set.range fun l ↦ ψ j l t) =
        Submodule.span ℂ (Set.range fun l ↦ toEuc (x j l t))) ∧
      ((∀ i t a, (x j i t a).im = 0) → ∀ l t a, ((ψ j l t).ofLp a).im = 0) := fun j ↦
    analyticOnNhd_gramSchmidtNormed_complex (m := m j)
      (fun l a t _ ↦ by
        simp only [x, Matrix.mulVec, dotProduct]
        exact Finset.analyticAt_fun_sum _ fun b _ ↦ (hU_an j a b t trivial).fun_mul
          analyticAt_const) (hx_li j)
  have hψ_mem : ∀ j l t, ψ j l t ∈ LinearMap.range (D.P j t).toEuclideanLin := fun j l t ↦ by
    refine Submodule.span_le.mpr ?_
      (by rw [← (hψ_spec j).2.2.1 t]; exact Submodule.subset_span ⟨l, rfl⟩)
    rintro _ ⟨i, rfl⟩; obtain ⟨w, hw⟩ := hv₀_mem j i; refine ⟨(U j t).toEuclideanLin w, ?_⟩; ext a
    have ha := congrArg (fun z : EuclideanSpace ℂ (Fin d) ↦ (U j t *ᵥ z.ofLp) a) hw
    have hpu := congrFun (congrArg (· *ᵥ w.ofLp) (hrel j t).2.2) a
    simp only [x, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] at ha hpu ⊢; exact hpu.trans ha
  have hall_ψ_orth : ∀ t : ℝ, Orthonormal ℂ (fun p : Σ j : Fin D.k, Fin (m j) ↦ ψ p.1 p.2 t) :=
    fun t ↦ ⟨fun p ↦ ((hψ_spec p.1).2.1 t).1 p.2, fun p₁ p₂ hne ↦ by
      by_cases hj : p₁.1 = p₂.1
      · rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩; dsimp only at hj; subst hj
        exact ((hψ_spec j₁).2.1 t).2 fun hl ↦ hne (congrArg _ hl)
      · exact horth_range hj (hψ_mem p₁.1 p₁.2 t) (hψ_mem p₂.1 p₂.2 t)⟩
  have hall_ψ_span : ∀ t : ℝ,
      Submodule.span ℂ (Set.range fun p : Σ j : Fin D.k, Fin (m j) ↦ ψ p.1 p.2 t) = ⊤ := by
    intro t
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card (hall_ψ_orth t).linearIndependent, Fintype.card_congr eIdx.symm,
      Fintype.card_fin, finrank_euclideanSpace_fin]
  refine ⟨D, m, ψ, ⟨eIdx⟩, fun j ↦ (hψ_spec j).1, fun j ↦ (hψ_spec j).2.1, hψ_mem, hall_ψ_span,
    horth_range, fun hreal j l t a ↦ (hψ_spec j).2.2.2 (fun i s b ↦ by
      simp only [x, Matrix.mulVec, dotProduct, Complex.im_sum]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hre := fun s' a' b' ↦ D.real_entries (fun u _ ↦ hreal u) j s' trivial a' b'
      rw [Complex.mul_im, hU_real j hre s b c, hv₀_real j (hre 0) i c]; ring) l t a⟩

private lemma exists_analytic_orthonormal_eigenbasis_hermitian_fin_family {d : ℕ}
    {H : ℝ → Mat d} (hH_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ H t a b) Set.univ)
    (hH_herm : ∀ t : ℝ, (H t).IsHermitian) :
    ∃ (lam : Fin d → ℝ → ℝ) (φ : Fin d → ℝ → EuclideanSpace ℂ (Fin d)),
      (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
      (∀ k a, AnalyticOnNhd ℝ (fun t ↦ (φ k t).ofLp a) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℂ (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : Fin d), H t *ᵥ (φ k t).ofLp = (lam k t : ℂ) • (φ k t).ofLp) ∧
      ((∀ t a b, (H t a b).im = 0) → ∀ (t : ℝ) (k : Fin d) (a : Fin d),
        ((φ k t).ofLp a).im = 0) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun _ ↦ ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩, fun _ k ↦ Fin.elim0 k,
      fun _ _ k ↦ Fin.elim0 k⟩
  obtain ⟨D, m, ψ, ⟨eIdx⟩, hψ_an, hψ_orth, hψ_mem, _, horth_range, hψ_real⟩ :=
    exists_analytic_decomp_frames hd hH_an hH_herm
  refine ⟨fun k t ↦ D.lam (eIdx k).1 t, fun k t ↦ ψ (eIdx k).1 (eIdx k).2 t,
    fun k ↦ D.lam_an (eIdx k).1, fun k a ↦ hψ_an (eIdx k).1 (eIdx k).2 a,
    fun t ↦ ⟨fun k ↦ (hψ_orth (eIdx k).1 t).1 (eIdx k).2, fun k₁ k₂ hne ↦ by
      dsimp only; rcases p1_def : eIdx k₁ with ⟨j₁, l₁⟩; rcases p2_def : eIdx k₂ with ⟨j₂, l₂⟩
      by_cases hj : j₁ = j₂
      · subst hj; exact @(hψ_orth j₁ t).2 l₁ l₂ fun hleq ↦
          eIdx.injective.ne hne (p1_def.trans (by rw [hleq, ← p2_def]))
      · exact horth_range hj (hψ_mem j₁ l₁ t) (hψ_mem j₂ l₂ t)⟩,
    fun t k ↦ by
      dsimp only
      obtain ⟨w, hw⟩ := hψ_mem (eIdx k).1 (eIdx k).2 t
      rw [← hw]
      ext a
      have heig := congrFun (congrArg (· *ᵥ w.ofLp) (D.eig (eIdx k).1 t trivial)) a
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.smul_mulVec] using heig,
    fun hreal t k a ↦ hψ_real hreal (eIdx k).1 (eIdx k).2 t a⟩

private lemma exists_analytic_orthonormal_eigenbasis_normal_fin {d : ℕ}
    {A : ℝ → Mat d} (hA_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ A t a b) Set.univ)
    (hA_norm : ∀ t : ℝ, IsStarNormal (A t)) :
    ∃ (lam : Fin d → ℝ → ℂ) (φ : Fin d → ℝ → EuclideanSpace ℂ (Fin d)),
      (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
      (∀ k a, AnalyticOnNhd ℝ (fun t ↦ (φ k t).ofLp a) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℂ (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : Fin d), A t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun _ ↦ ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩, fun _ k ↦ Fin.elim0 k⟩
  let H₁ : ℝ → Mat d := fun t ↦ (1 / 2 : ℂ) • (A t + (A t)ᴴ)
  let H₂ : ℝ → Mat d := fun t ↦ (-(Complex.I / 2)) • (A t - (A t)ᴴ)
  have hA_decomp : ∀ t : ℝ, A t = H₁ t + Complex.I • H₂ t := fun t ↦ by
    dsimp only [H₁, H₂]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (A t a b - (A t)ᴴ a b) / 2 * Complex.I_sq
  have hH₁_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ H₁ t a b) Set.univ := fun a b t _ ↦
    analyticAt_const.mul ((hA_an a b t trivial).add ((Complex.conjCLE.analyticAt _).comp
      (hA_an b a t trivial)))
  have hH₂_an : ∀ a b, AnalyticOnNhd ℝ (fun t ↦ H₂ t a b) Set.univ := fun a b t _ ↦
    analyticAt_const.mul ((hA_an a b t trivial).sub ((Complex.conjCLE.analyticAt _).comp
      (hA_an b a t trivial)))
  have hH₁_herm : ∀ t : ℝ, (H₁ t).IsHermitian := fun t ↦ by
    ext a b
    simp only [H₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_one,
      Complex.conj_ofNat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, add_comm]
  have hH₂_herm : ∀ t : ℝ, (H₂ t).IsHermitian := fun t ↦ by
    ext a b
    simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_neg, map_div₀, Complex.conj_I,
      Complex.conj_ofNat, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hH_comm : ∀ t : ℝ, H₁ t * H₂ t = H₂ t * H₁ t := fun t ↦ by
    have hstar : (A t)ᴴ * A t = A t * (A t)ᴴ := (hA_norm t).star_comm_self
    dsimp only [H₁, H₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm (1 / 2 : ℂ) _]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul,
      Matrix.sub_mul, hstar]
  obtain ⟨D, m, ψ, ⟨eIdx⟩, hψ_an, hψ_orth, hψ_mem, hall_ψ_span, horth_range, _⟩ :=
    exists_analytic_decomp_frames hd hH₁_an hH₁_herm
  have hcomm_sep : ∀ (t : ℝ), (∀ j₁ j₂ : Fin D.k, j₁ ≠ j₂ → D.lam j₁ t ≠ D.lam j₂ t) →
      ∀ j : Fin D.k, H₂ t * D.P j t = D.P j t * H₂ t := by
    intro t ht_sep j
    have hterm : ∀ l : Fin D.k, l ≠ j → D.P l t * H₂ t * D.P j t = 0 := by
      intro l hlj
      have hPl : D.P l t * H₁ t = (D.lam l t : ℂ) • D.P l t := by
        have hc := congrArg Matrix.conjTranspose (D.eig l t trivial)
        rwa [Matrix.conjTranspose_mul, (hH₁_herm t).eq, Matrix.conjTranspose_smul,
          (D.herm l t trivial).eq, Complex.star_def, Complex.conj_ofReal] at hc
      have heq1 : (D.lam l t : ℂ) • (D.P l t * H₂ t * D.P j t) =
          (D.lam j t : ℂ) • (D.P l t * H₂ t * D.P j t) := by
        calc (D.lam l t : ℂ) • (D.P l t * H₂ t * D.P j t)
            = ((D.lam l t : ℂ) • D.P l t) * H₂ t * D.P j t := by
              rw [smul_mul_assoc, smul_mul_assoc]
          _ = D.P l t * (H₁ t * H₂ t) * D.P j t := by
              rw [← hPl, Matrix.mul_assoc (D.P l t) (H₁ t) (H₂ t)]
          _ = D.P l t * H₂ t * (H₁ t * D.P j t) := by
              rw [hH_comm t, ← Matrix.mul_assoc (D.P l t) (H₂ t) (H₁ t), Matrix.mul_assoc]
          _ = (D.lam j t : ℂ) • (D.P l t * H₂ t * D.P j t) := by
              rw [D.eig j t trivial, mul_smul_comm]
      have hdiff : ((D.lam l t - D.lam j t : ℝ) : ℂ) • (D.P l t * H₂ t * D.P j t) = 0 := by
        push_cast; rw [sub_smul, heq1, sub_self]
      exact (smul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr
        (ht_sep l j hlj)))
    have hleft : H₂ t * D.P j t = D.P j t * H₂ t * D.P j t := by
      calc H₂ t * D.P j t = (∑ l : Fin D.k, D.P l t) * H₂ t * D.P j t := by
            rw [D.sum_one t trivial, Matrix.one_mul]
        _ = ∑ l : Fin D.k, D.P l t * H₂ t * D.P j t := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = D.P j t * H₂ t * D.P j t :=
            Finset.sum_eq_single j (fun l _ hlj ↦ hterm l hlj)
              (fun hj ↦ absurd (Finset.mem_univ j) hj)
    have hright : D.P j t * H₂ t = D.P j t * H₂ t * D.P j t := by
      have hc := congrArg Matrix.conjTranspose hleft
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (D.herm j t trivial).eq, (hH₂_herm t).eq, ← Matrix.mul_assoc] at hc
    exact hleft.trans hright.symm
  have hcomm_P : ∀ (j : Fin D.k) (t : ℝ), H₂ t * D.P j t = D.P j t * H₂ t := by
    have hsep_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ j₁ j₂ : Fin D.k, j₁ ≠ j₂ → D.lam j₁ t ≠ D.lam j₂ t := by
      refine (Filter.eventually_all.mpr fun p : Fin D.k × Fin D.k ↦
        show ∀ᶠ t in 𝓝[≠] (0 : ℝ), p.1 ≠ p.2 → D.lam p.1 t ≠ D.lam p.2 t from ?_).mono
        fun t ht j₁ j₂ hj ↦ ht (j₁, j₂) hj
      by_cases hij : p.1 = p.2
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
      · have han : AnalyticOnNhd ℝ (fun t ↦ D.lam p.1 t - D.lam p.2 t) Set.univ := fun t _ ↦
          (D.lam_an p.1 t trivial).sub (D.lam_an p.2 t trivial)
        exact ((AnalyticAt.eventually_eq_zero_or_eventually_ne_zero (han 0 trivial)).resolve_left
          fun h0 ↦ by
            obtain ⟨ts, _, hne⟩ := D.distinct p.1 p.2 hij
            exact hne (sub_eq_zero.mp (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
              han isPreconnected_univ (Set.mem_univ 0) h0 (Set.mem_univ ts)))).mono
          fun t ht _ ↦ sub_ne_zero.mp ht
    intro j t
    ext a b
    refine sub_eq_zero.mp <| AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure
      (fun s _ ↦ (analyticOnNhd_mat_mul hH₂_an (D.P_an j) a b s trivial).sub
        (analyticOnNhd_mat_mul (D.P_an j) hH₂_an a b s trivial))
      isPreconnected_univ (Set.mem_univ (0 : ℝ))
      (Metric.mem_closure_iff.mpr fun ε hε ↦ by
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsep_ev)
        set s : ℝ := min ε δ / 2
        have hs_pos : 0 < s := by dsimp only [s]; positivity
        have hs_lt : s < min ε δ := div_lt_self (lt_min hε hδ) one_lt_two
        refine ⟨s, ⟨sub_eq_zero.mpr (congrFun (congrFun (hcomm_sep s (hδ_sub
          (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
              exact hs_lt.trans_le (min_le_right _ _)) hs_pos.ne') j) a) b),
          hs_pos.ne'⟩, ?_⟩
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hs_pos]
        exact hs_lt.trans_le (min_le_left _ _)) (Set.mem_univ t)
  have hH₂_in_range : ∀ j l t,
      (H₂ t).toEuclideanLin (ψ j l t) ∈ LinearMap.range (D.P j t).toEuclideanLin := by
    intro j l t
    obtain ⟨w, hw⟩ := hψ_mem j l t
    refine ⟨(H₂ t).toEuclideanLin ((D.P j t).toEuclideanLin w), ?_⟩
    rw [← hw]
    ext a
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hcomm_P j t, ← Matrix.mul_assoc, D.idem j t trivial]
  let hall_ψ_orth : ∀ t : ℝ, Orthonormal ℂ (fun p : Σ j : Fin D.k, Fin (m j) ↦ ψ p.1 p.2 t) :=
    fun t ↦ ⟨fun p ↦ (hψ_orth p.1 t).1 p.2, fun p₁ p₂ hne ↦ by
      by_cases hj : p₁.1 = p₂.1
      · rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩; dsimp only at hj; subst hj
        exact (hψ_orth j₁ t).2 fun hl ↦ hne (congrArg _ hl)
      · exact horth_range hj (hψ_mem p₁.1 p₁.2 t) (hψ_mem p₂.1 p₂.2 t)⟩
  have hH₂_expand : ∀ j l t,
      (H₂ t).toEuclideanLin (ψ j l t) =
        ∑ a : Fin (m j), ⟪ψ j a t, (H₂ t).toEuclideanLin (ψ j l t)⟫_ℂ • ψ j a t := by
    intro j l t
    have hexp := eq_sum_inner_of_orthonormal (hall_ψ_orth t) (hall_ψ_span t)
      ((H₂ t).toEuclideanLin (ψ j l t))
    conv_lhs => rw [hexp, Fintype.sum_sigma]
    exact Finset.sum_eq_single j (fun j' _ hj' ↦ Finset.sum_eq_zero fun a _ ↦ by
      rw [horth_range hj' (hψ_mem j' a t) (hH₂_in_range j l t), zero_smul])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)
  let B : ∀ j : Fin D.k, ℝ → Matrix (Fin (m j)) (Fin (m j)) ℂ := fun j t a b ↦
    ⟪ψ j a t, (H₂ t).toEuclideanLin (ψ j b t)⟫_ℂ
  have hB_an : ∀ (j : Fin D.k) (a b : Fin (m j)),
      AnalyticOnNhd ℝ (fun t ↦ B j t a b) Set.univ := fun j a b t _ ↦ by
    have hrew : (fun s ↦ B j s a b) = fun s ↦
        ∑ p : Fin d, star ((ψ j a s).ofLp p) * ∑ q : Fin d, H₂ s p q * (ψ j b s).ofLp q := by
      funext s
      simp [B, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
        Matrix.mulVec, mul_comm]
    rw [hrew]
    exact Finset.analyticAt_fun_sum _ fun p _ ↦
      ((Complex.conjCLE.analyticAt _).comp (hψ_an j a p t trivial)).fun_mul
        (Finset.analyticAt_fun_sum _ fun q _ ↦
          (hH₂_an p q t trivial).fun_mul (hψ_an j b q t trivial))
  have hB_herm : ∀ (j : Fin D.k) (t : ℝ), (B j t).IsHermitian := fun j t ↦ by
    ext a b
    change star (B j t b a) = B j t a b
    dsimp only [B]
    rw [Complex.star_def, inner_conj_symm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.star_mulVec]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, (hH₂_herm t).eq, dotProduct_comm]
  have hB_diag := fun j : Fin D.k ↦
    exists_analytic_orthonormal_eigenbasis_hermitian_fin_family (hB_an j) (hB_herm j)
  choose lam₂ c hlam₂_an hc_an hc_orth hc_eig hc_real using hB_diag
  let φ_sig : (Σ j : Fin D.k, Fin (m j)) → ℝ → EuclideanSpace ℂ (Fin d) :=
    fun p t ↦ ∑ b : Fin (m p.1), (c p.1 p.2 t).ofLp b • ψ p.1 b t
  let lam_sig : (Σ j : Fin D.k, Fin (m j)) → ℝ → ℂ :=
    fun p t ↦ (D.lam p.1 t : ℂ) + Complex.I * (lam₂ p.1 p.2 t : ℂ)
  have hφ_sig_mem : ∀ p t, φ_sig p t ∈ LinearMap.range (D.P p.1 t).toEuclideanLin := fun p t ↦
    Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hψ_mem p.1 b t)
  refine ⟨fun k ↦ lam_sig (eIdx k), fun k ↦ φ_sig (eIdx k), fun k t _ ↦ ?_, fun k a t _ ↦ ?_,
    fun t ↦ ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩, fun t k ↦ ?_⟩
  · exact ((Complex.ofRealCLM.analyticAt _).comp (D.lam_an (eIdx k).1 t trivial)).add
      (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
        (hlam₂_an (eIdx k).1 (eIdx k).2 t trivial)))
  · have hsum_a : (fun s ↦ (φ_sig (eIdx k) s).ofLp a) = fun s ↦
        ∑ b : Fin (m (eIdx k).1), (c (eIdx k).1 (eIdx k).2 s).ofLp b *
          (ψ (eIdx k).1 b s).ofLp a := by
      funext s
      simp [φ_sig, Finset.sum_apply]
    rw [hsum_a]
    exact Finset.analyticAt_fun_sum _ fun b _ ↦
      (hc_an (eIdx k).1 (eIdx k).2 b t trivial).fun_mul (hψ_an (eIdx k).1 b a t trivial)
  · have hinner_self : ∀ (j : Fin D.k) (s₁ s₂ : Fin (m j)),
        ⟪φ_sig ⟨j, s₁⟩ t, φ_sig ⟨j, s₂⟩ t⟫_ℂ = ⟪c j s₁ t, c j s₂ t⟫_ℂ := fun j s₁ s₂ ↦ by
      dsimp only [φ_sig]
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right]
      trans ∑ b₁ : Fin (m j), star ((c j s₁ t).ofLp b₁) * (c j s₂ t).ofLp b₁
      · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_eq_single b₁]
        · rw [inner_self_eq_norm_sq_to_K, (hψ_orth j t).1 b₁]; norm_num
        · intro b₂ _ hb₂; rw [(hψ_orth j t).2 hb₂.symm, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hsq : ‖φ_sig (eIdx k) t‖ ^ 2 = 1 := by
      rcases eIdx k with ⟨j, s⟩
      have h1 := hinner_self j s s
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, (hc_orth j t).1 s] at h1
      have h1' : ((‖φ_sig ⟨j, s⟩ t‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h1
      exact Complex.ofReal_inj.mp h1'
    nlinarith [norm_nonneg (φ_sig (eIdx k) t)]
  · dsimp only
    rcases p1_def : eIdx k₁ with ⟨j₁, s₁⟩
    rcases p2_def : eIdx k₂ with ⟨j₂, s₂⟩
    by_cases hj : j₁ = j₂
    · subst hj
      have hs : s₁ ≠ s₂ := fun hleq ↦ eIdx.injective.ne hne (p1_def.trans (by rw [hleq, ← p2_def]))
      dsimp only [φ_sig]
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right]
      have hsum : ∑ x : Fin (m j₁), ∑ y : Fin (m j₁),
          star ((c j₁ s₁ t).ofLp x) * ((c j₁ s₂ t).ofLp y * ⟪ψ j₁ x t, ψ j₁ y t⟫_ℂ) =
          ⟪c j₁ s₁ t, c j₁ s₂ t⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single x]
        · rw [inner_self_eq_norm_sq_to_K, (hψ_orth j₁ t).1 x]; norm_num; ring
        · intro y _ hyx; rw [(hψ_orth j₁ t).2 hyx.symm, mul_zero, mul_zero]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      exact hsum.trans ((hc_orth j₁ t).2 hs)
    · exact horth_range hj (hφ_sig_mem ⟨j₁, s₁⟩ t) (hφ_sig_mem ⟨j₂, s₂⟩ t)
  · dsimp only
    rcases eIdx k with ⟨j, s⟩
    have hmem : φ_sig ⟨j, s⟩ t ∈ LinearMap.range (D.P j t).toEuclideanLin :=
      hφ_sig_mem ⟨j, s⟩ t
    obtain ⟨w, hw⟩ := hmem
    have hH₁_eig : H₁ t *ᵥ (φ_sig ⟨j, s⟩ t).ofLp = (D.lam j t : ℂ) • (φ_sig ⟨j, s⟩ t).ofLp := by
      rw [← hw]
      ext a
      have heig := congrFun (congrArg (· *ᵥ w.ofLp) (D.eig j t trivial)) a
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.smul_mulVec] using heig
    have hH₂_eig_lin :
        (H₂ t).toEuclideanLin (φ_sig ⟨j, s⟩ t) = (lam₂ j s t : ℂ) • φ_sig ⟨j, s⟩ t := by
      dsimp only [φ_sig]
      rw [map_sum]
      have h1 : (∑ b : Fin (m j), (H₂ t).toEuclideanLin ((c j s t).ofLp b • ψ j b t)) =
          ∑ b : Fin (m j), ∑ a : Fin (m j), ((c j s t).ofLp b * B j t a b) • ψ j a t := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [LinearMap.map_smul, hH₂_expand j b t, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_smul]
      rw [h1, Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_smul, smul_smul]
      refine congrArg (· • ψ j a t) ?_
      have heig_a := congrFun (hc_eig j t s) a
      simpa [Matrix.mulVec, dotProduct, mul_comm] using heig_a
    have hH₂_eig : H₂ t *ᵥ (φ_sig ⟨j, s⟩ t).ofLp = (lam₂ j s t : ℂ) • (φ_sig ⟨j, s⟩ t).ofLp := by
      ext a
      exact congrArg (fun z : EuclideanSpace ℂ (Fin d) ↦ z.ofLp a) hH₂_eig_lin
    have hdecomp : A t *ᵥ (φ_sig ⟨j, s⟩ t).ofLp =
        H₁ t *ᵥ (φ_sig ⟨j, s⟩ t).ofLp + Complex.I • (H₂ t *ᵥ (φ_sig ⟨j, s⟩ t).ofLp) := by
      rw [hA_decomp t, Matrix.add_mulVec, Matrix.smul_mulVec (b := Complex.I) (M := H₂ t)]
    rw [hdecomp, hH₁_eig, hH₂_eig, smul_smul, ← add_smul]

private lemma reindex_eigenbasis {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {H : ℝ → Matrix n n 𝕜} (e : n ≃ Fin (Fintype.card n))
    {lamf : Fin (Fintype.card n) → ℝ → 𝕜}
    {φf : Fin (Fintype.card n) → ℝ → EuclideanSpace 𝕜 (Fin (Fintype.card n))}
    (hφ : ∀ k i, AnalyticOnNhd ℝ (fun t ↦ (φf k t).ofLp i) Set.univ)
    (horth : ∀ t : ℝ, Orthonormal 𝕜 (fun k ↦ φf k t))
    (heig : ∀ (t : ℝ) (k : Fin (Fintype.card n)),
      (H t).submatrix e.symm e.symm *ᵥ (φf k t).ofLp = lamf k t • (φf k t).ofLp) :
    ∃ (φ : n → ℝ → EuclideanSpace 𝕜 n),
      (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧
      (∀ t : ℝ, Orthonormal 𝕜 (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : n), H t *ᵥ (φ k t).ofLp = lamf (e k) t • (φ k t).ofLp) := by
  let φ : n → ℝ → EuclideanSpace 𝕜 n := fun k t ↦ toEuc fun i ↦ (φf (e k) t).ofLp (e i)
  have hinner : ∀ t k₁ k₂, ⟪φ k₁ t, φ k₂ t⟫_𝕜 = ⟪φf (e k₁) t, φf (e k₂) t⟫_𝕜 := fun t k₁ k₂ ↦ by
    simp only [φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact e.sum_comp fun a ↦ (φf (e k₂) t).ofLp a * star ((φf (e k₁) t).ofLp a)
  refine ⟨φ, fun k t _ ↦ analyticAt_euclideanSpace fun i ↦ hφ (e k) (e i) t trivial,
    fun t ↦ ⟨fun k ↦ by
      have hsq : ‖φ k t‖ ^ 2 = 1 := by
        rw [← RCLike.ofReal_inj (K := 𝕜)]
        push_cast
        rw [← inner_self_eq_norm_sq_to_K, hinner, inner_self_eq_norm_sq_to_K, (horth t).1 (e k)]
        norm_num
      nlinarith [norm_nonneg (φ k t)], fun k₁ k₂ hne ↦ by
      dsimp only; rw [hinner, (horth t).2 (e.injective.ne hne)]⟩,
    fun t k ↦ by
      ext i; have hi := congrFun (heig t (e k)) (e i)
      simp only [φ, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [← e.sum_comp fun a ↦ H t i (e.symm a) * (φf (e k) t).ofLp a] at hi
      simpa using hi⟩

public section

/-- **Kato–Rellich Theorem (Analytic Normal Matrix Family).** Every globally real-analytic family
`A : ℝ → Matrix n n ℂ` of normal matrices on a finite index type `n` admits globally real-analytic
eigenvalues `lam : n → ℝ → ℂ` and eigenvectors `φ : n → ℝ → EuclideanSpace ℂ n` that form a
complex-orthonormal eigenbasis at every `t ∈ ℝ`. -/
theorem exists_analytic_orthonormal_eigenbasis_normal {n : Type*} [Fintype n]
    {A : ℝ → Matrix n n ℂ}
    (hA_an : ∀ i j, AnalyticOnNhd ℝ (fun t ↦ A t i j) Set.univ)
    (hA_norm : ∀ t : ℝ, IsStarNormal (A t)) :
    ∃ (lam : n → ℝ → ℂ) (φ : n → ℝ → EuclideanSpace ℂ n),
      (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℂ (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : n), A t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp) := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  obtain ⟨lamf, φf, hlam, hφ, horth, heig⟩ := exists_analytic_orthonormal_eigenbasis_normal_fin
    (fun i j ↦ hA_an (e.symm i) (e.symm j)) fun t ↦ by
      refine ⟨?_⟩
      change star ((A t).submatrix e.symm e.symm) * (A t).submatrix e.symm e.symm =
        (A t).submatrix e.symm e.symm * star ((A t).submatrix e.symm e.symm)
      ext i j
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.conjTranspose_apply]
      have h1 := congrFun (congrFun (hA_norm t).star_comm_self (e.symm i)) (e.symm j)
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply] at h1
      rw [e.symm.sum_comp fun x ↦ star (A t x (e.symm i)) * A t x (e.symm j),
        e.symm.sum_comp fun x ↦ A t (e.symm i) x * star (A t (e.symm j) x)]
      exact h1
  obtain ⟨φ, hφ_an, horth_n, heig_n⟩ := reindex_eigenbasis e hφ horth heig
  exact ⟨fun k t ↦ lamf (e k) t, φ, fun k ↦ hlam (e k), hφ_an, horth_n, heig_n⟩

/-- **Kato–Rellich Theorem (Analytic Complex Hermitian Family).** Every globally real-analytic
family `H : ℝ → Matrix n n ℂ` of complex Hermitian matrices on a finite index type `n` admits
globally real-analytic real eigenvalues `lam : n → ℝ → ℝ` and vectors
`φ : n → ℝ → EuclideanSpace ℂ n` that form a complex-orthonormal eigenbasis at every `t ∈ ℝ`. -/
theorem exists_analytic_orthonormal_eigenbasis_hermitian_family {n : Type*} [Fintype n]
    {H : ℝ → Matrix n n ℂ}
    (hH_an : ∀ i j, AnalyticOnNhd ℝ (fun t ↦ H t i j) Set.univ)
    (hH_herm : ∀ t : ℝ, (H t).IsHermitian) :
    ∃ (lam : n → ℝ → ℝ) (φ : n → ℝ → EuclideanSpace ℂ n),
      (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℂ (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : n), H t *ᵥ (φ k t).ofLp = (lam k t : ℂ) • (φ k t).ofLp) := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  obtain ⟨lamf, φf, hlam, hφ, horth, heig, _⟩ :=
    exists_analytic_orthonormal_eigenbasis_hermitian_fin_family
      (fun i j ↦ hH_an (e.symm i) (e.symm j)) fun t ↦ by
        ext i j
        change star (H t (e.symm j) (e.symm i)) = H t (e.symm i) (e.symm j)
        exact (hH_herm t).apply (e.symm i) (e.symm j)
  obtain ⟨φ, hφ_an, horth_n, heig_n⟩ :=
    reindex_eigenbasis (lamf := fun k t ↦ (lamf k t : ℂ)) e hφ horth heig
  exact ⟨fun k t ↦ lamf (e k) t, φ, fun k ↦ hlam (e k), hφ_an, horth_n, heig_n⟩

/-- **Kato–Rellich Theorem (Complex Hermitian Linear Pencil).** Every linear pencil
`A + t • B` of complex Hermitian matrices on a finite index type `n` admits globally
real-analytic eigenvalues `lam : n → ℝ → ℝ` and vectors `φ : n → ℝ → EuclideanSpace ℂ n`
that form a complex-orthonormal eigenbasis at every `t ∈ ℝ`. -/
theorem exists_analytic_orthonormal_eigenbasis_hermitian {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (lam : n → ℝ → ℝ) (φ : n → ℝ → EuclideanSpace ℂ n), (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧ (∀ t : ℝ, Orthonormal ℂ (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : n), (A + (t : ℂ) • B) *ᵥ (φ k t).ofLp = (lam k t : ℂ) • (φ k t).ofLp) :=
  exists_analytic_orthonormal_eigenbasis_hermitian_family
    (fun i j t _ ↦ analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const))
    fun t ↦ hA.add (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, hB.eq])

/-- **Kato–Rellich Theorem (Analytic Real Symmetric Family).** Every globally real-analytic
family `H : ℝ → Matrix n n ℝ` of real symmetric matrices on a finite index type `n` admits
globally real-analytic eigenvalues `lam : n → ℝ → ℝ` and vectors `φ : n → ℝ → EuclideanSpace ℝ n`
that form a real-orthonormal eigenbasis at every `t ∈ ℝ`. -/
theorem exists_analytic_orthonormal_eigenbasis_real_family {n : Type*} [Fintype n]
    {H : ℝ → Matrix n n ℝ}
    (hH_an : ∀ i j, AnalyticOnNhd ℝ (fun t ↦ H t i j) Set.univ)
    (hH_herm : ∀ t : ℝ, (H t).IsHermitian) :
    ∃ (lam : n → ℝ → ℝ) (φ : n → ℝ → EuclideanSpace ℝ n),
      (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : n), H t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp) := by
  classical
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let HC : ℝ → Mat (Fintype.card n) := fun t i j ↦ (H t (e.symm i) (e.symm j) : ℂ)
  have hHermC : ∀ t : ℝ, (HC t).IsHermitian := fun t ↦ by
    ext i j; rw [Matrix.conjTranspose_apply]
    simp only [HC, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun (hH_herm t) (e.symm i)) (e.symm j))
  obtain ⟨lamf, φc, hlam, hφc, horthc, heigc, hreal⟩ :=
    exists_analytic_orthonormal_eigenbasis_hermitian_fin_family
      (fun i j t _ ↦ (Complex.ofRealCLM.analyticAt _).comp (hH_an (e.symm i) (e.symm j) t trivial))
      hHermC
  have hrc := hreal (fun _ _ _ ↦ rfl)
  let φf : Fin (Fintype.card n) → ℝ → EuclideanSpace ℝ (Fin (Fintype.card n)) :=
    fun k t ↦ toEuc fun i ↦ ((φc k t).ofLp i).re
  have hinner : ∀ t k₁ k₂, ((⟪φf k₁ t, φf k₂ t⟫_ℝ : ℝ) : ℂ) = ⟪φc k₁ t, φc k₂ t⟫_ℂ :=
    fun t k₁ k₂ ↦ by
      rw [← toC_inner, show toC (φf k₁ t) = φc k₁ t by ext i; simp [toC, φf, Complex.ext_iff, hrc],
        show toC (φf k₂ t) = φc k₂ t by ext i; simp [toC, φf, Complex.ext_iff, hrc]]
  obtain ⟨φ, hφ_an, horth, heig⟩ := reindex_eigenbasis (H := H) e
    (fun k i t _ ↦ (Complex.reCLM.analyticAt _).comp (hφc k i t trivial)) (fun t ↦ ⟨fun k ↦ by
      have hsq : ‖φf k t‖ ^ 2 = 1 := Complex.ofReal_inj.mp (by
        rw [← real_inner_self_eq_norm_sq, hinner, inner_self_eq_norm_sq_to_K, (horthc t).1 k]
        norm_num)
      nlinarith [norm_nonneg (φf k t)], fun k₁ k₂ hne ↦ by
      dsimp only; rw [← Complex.ofReal_inj, hinner, (horthc t).2 hne, Complex.ofReal_zero]⟩)
    (fun t k ↦ by
      ext i
      have hi := congrArg Complex.re (congrFun (heigc t k) i)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      simpa [φf, HC, Matrix.mulVec, dotProduct, hrc t k] using hi)
  exact ⟨fun k t ↦ lamf (e k) t, φ, fun k ↦ hlam (e k), hφ_an, horth, heig⟩

/-- **Kato–Rellich Theorem (Real Symmetric Linear Pencil).** Every linear pencil
`pencil A B t = A + t • B` of real symmetric matrices on a finite index type `n` admits globally
real-analytic eigenvalues `lam : n → ℝ → ℝ` and vectors `φ : n → ℝ → EuclideanSpace ℝ n`
that form an orthonormal basis of eigenvectors at every `t ∈ ℝ`. -/
theorem exists_analytic_orthonormal_eigenbasis_real {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (lam : n → ℝ → ℝ) (φ : n → ℝ → EuclideanSpace ℝ n), (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧ (∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : n), pencil A B t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp) :=
  exists_analytic_orthonormal_eigenbasis_real_family
    (fun i j t _ ↦ by
      simp only [pencil_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact analyticAt_const.add (analyticAt_id.mul analyticAt_const))
    (pencil_isHermitian hA hB)

/-- **Kato–Rellich Theorem (Self-Adjoint Endomorphism Family on a Finite-Dimensional Complex Inner
Product Space).** Every globally real-analytic family `T : ℝ → (U →ₗ[ℂ] U)` of symmetric
`ℂ`-linear endomorphisms on a finite-dimensional complex inner product space `U` admits globally
real-analytic eigenvalues and a complex-orthonormal eigenbasis at every `t ∈ ℝ`. -/
theorem exists_analytic_orthonormal_eigenbasis_subspace_family
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    {T : ℝ → (U →ₗ[ℂ] U)} (hT_an : ∀ u : U, AnalyticOnNhd ℝ (fun t ↦ T t u) Set.univ)
    (hT_sym : ∀ t : ℝ, (T t).IsSymmetric) :
    ∃ (lam : Fin (Module.finrank ℂ U) → ℝ → ℝ) (φ : Fin (Module.finrank ℂ U) → ℝ → U),
      (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧ (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℂ (fun k ↦ φ k t)) ∧ (∀ (t : ℝ) (k : Fin (Module.finrank ℂ U)),
        T t (φ k t) = (lam k t : ℂ) • φ k t) := by
  classical
  let b := stdOrthonormalBasis ℂ U
  have hsym_herm : ∀ (t : ℝ), (LinearMap.toMatrix b.toBasis b.toBasis (T t)).IsHermitian :=
    fun t ↦ by
      ext i j; simp only [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply, Complex.star_def]
      rw [inner_conj_symm]; exact hT_sym t (b i) (b j)
  have hM_an : ∀ i j,
      AnalyticOnNhd ℝ (fun t ↦ LinearMap.toMatrix b.toBasis b.toBasis (T t) i j) Set.univ :=
    fun i j t _ ↦ by
      let fCLM : U →L[ℝ] ℂ :=
        ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin (Module.finrank ℂ U)) →L[ℂ] ℂ).comp
          b.repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis]
      exact (fCLM.analyticAt _).comp (hT_an (b j) t trivial)
  obtain ⟨lam, φf, hlam_an, hφ_an, horthf, heigf, _⟩ :=
    exists_analytic_orthonormal_eigenbasis_hermitian_fin_family hM_an hsym_herm
  let φ : Fin (Module.finrank ℂ U) → ℝ → U := fun k t ↦ b.repr.symm (φf k t)
  have hT_repr : ∀ (t : ℝ) (k : Fin (Module.finrank ℂ U)),
      LinearMap.toMatrix b.toBasis b.toBasis (T t) *ᵥ (φf k t).ofLp =
        (b.repr (T t (φ k t))).ofLp := by
    intro t k; ext i
    have h := congrFun
      (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (T t) (b.repr.symm (φf k t))) i
    have hrepr : (b.toBasis.repr (b.repr.symm (φf k t)) : Fin (Module.finrank ℂ U) → ℂ) =
        (φf k t).ofLp := by
      ext j
      simp [OrthonormalBasis.coe_toBasis_repr_apply]
    simpa only [φ, hrepr, OrthonormalBasis.coe_toBasis_repr_apply,
      b.repr.apply_symm_apply] using h
  refine ⟨lam, φ, hlam_an, fun k t _ ↦
      ((b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).analyticAt
        (φf k t)).comp (analyticAt_euclideanSpace fun i ↦ hφ_an k i t trivial),
    fun t ↦ ⟨fun k ↦ by rw [← b.repr.norm_map, b.repr.apply_symm_apply]; exact (horthf t).1 k,
      fun k₁ k₂ hne ↦ by dsimp only; rw [← b.repr.inner_map_map, b.repr.apply_symm_apply,
        b.repr.apply_symm_apply]; exact (horthf t).2 hne⟩, fun t k ↦ b.repr.injective ?_⟩
  ext i; have hi := congrFun (heigf t k) i
  rw [← hT_repr t k, map_smul]
  simp only [φ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, b.repr.apply_symm_apply]
  simpa using hi

/-- **Kato–Rellich Theorem (Self-Adjoint Endomorphism Pencil on a Finite-Dimensional Complex Inner
Product Space).** Every linear pencil `T₀ + t • T₁` of symmetric `ℂ`-linear endomorphisms on a
finite-dimensional complex inner product space `U` admits globally real-analytic eigenvalues and a
complex-orthonormal eigenbasis at every `t ∈ ℝ`. -/
theorem exists_analytic_orthonormal_eigenbasis_subspace
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    {T₀ T₁ : U →ₗ[ℂ] U} (hT₀ : T₀.IsSymmetric) (hT₁ : T₁.IsSymmetric) :
    ∃ (lam : Fin (Module.finrank ℂ U) → ℝ → ℝ) (φ : Fin (Module.finrank ℂ U) → ℝ → U),
      (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧ (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℂ (fun k ↦ φ k t)) ∧ (∀ (t : ℝ) (k : Fin (Module.finrank ℂ U)),
        (T₀ + (t : ℂ) • T₁) (φ k t) = (lam k t : ℂ) • φ k t) :=
  exists_analytic_orthonormal_eigenbasis_subspace_family
    (fun u t _ ↦ analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).smul analyticAt_const))
    fun t ↦ fun x y ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, hT₀ x y, hT₁ x y]

end

end Papers.arxiv_2512_00278
