module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, "Hadamard's lemma in
   separable Hilbert spaces", arXiv:2502.11249, https://arxiv.org/abs/2502.11249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2502_11249.Defs

/-!
# Hadamard's Lemma in Separable Hilbert Spaces

Formalization of Section 3 (`Hadamard's lemma in separable Hilbert spaces`, Theorem
`th:Hadamard-lemma-2`) of Arian Bërdëllima, *Hadamard's lemma in separable Hilbert spaces*
(`arXiv:2502.11249`).

## Main declarations

* `Papers.arxiv_2502_11249.hadamardIntegral`: the Bochner integral
  $g(x) = \int_0^1 \nabla f(a + t(x - a))\,dt$.
* `Papers.arxiv_2502_11249.hadamardCoordIntegral`: the $k$-th orthonormal basis coordinate
  $g_k(x) = \langle g(x), u_k \rangle = \int_0^1 \langle \nabla f(a + t(x - a)), u_k \rangle\,dt$.
* `Papers.arxiv_2502_11249.contDiffOn_hadamardIntegral`: Fréchet $C^\infty$ smoothness of
  `hadamardIntegral f a` on any open star-convex neighborhood $U$ of $a$.
* `Papers.arxiv_2502_11249.hadamardIntegral_inner_sub`: the representation
  $f(x) = f(a) + \langle g(x), x - a \rangle$ for all $x \in U$.
* `Papers.arxiv_2502_11249.hadamard_lemma`: Theorem 1 (`th:Hadamard-lemma-2`) of the source
  preprint, establishing both inner-product and orthonormal-basis series representations with
  a smooth vector field $g : H \to H$ on $U$.

## Source correspondence

* Theorem 1 (`th:Hadamard-lemma-2`, lines 177–234 of
  `Hadamard_Lemma.tex`).

## Formalization Notes

None in Section 3; see `README.md#formalization-notes` for Section 4.2.
-/

@[expose] public section

namespace Papers.arxiv_2502_11249

open Set Topology Filter MeasureTheory intervalIntegral
open scoped InnerProductSpace

section HadamardLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The integral witness $g(x) = \int_0^1 \nabla f(a + t(x - a))\,dt$ for Hadamard's lemma. -/
noncomputable def hadamardIntegral (f : H → ℝ) (a x : H) : H :=
  ∫ t in (0 : ℝ)..1, gradient f (a + t • (x - a))

/-- The `k`-th orthonormal basis coordinate $g_k(x) = \langle g(x), b_k \rangle$ of
`hadamardIntegral f a x`. -/
noncomputable def hadamardCoordIntegral (f : H → ℝ) (b : HilbertBasis ℕ ℝ H) (a : H) (k : ℕ)
    (x : H) : ℝ :=
  coord b k (hadamardIntegral f a x)

private lemma continuousOn_gradient_line {f : H → ℝ} {U : Set H} {a x : H}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hx : x ∈ U) :
    ContinuousOn (fun t : ℝ ↦ gradient f (a + t • (x - a))) (uIcc (0 : ℝ) 1) := by
  have hgrad_cont : ContinuousOn (gradient f) U :=
    (contDiffOn_gradient_of_contDiffOn hU hf).continuousOn
  have hline_cont : Continuous (fun t : ℝ ↦ a + t • (x - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine hgrad_cont.comp hline_cont.continuousOn fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact starConvex_line_mem hstar hx ht.1 ht.2

/-- Each coordinate $g_k(x)$ of `hadamardIntegral f a x` equals the scalar interval integral
$\int_0^1 \langle \nabla f(a + t(x - a)), b_k \rangle\,dt$. -/
theorem hadamardCoordIntegral_eq_integral {f : H → ℝ} {U : Set H} {a x : H}
    (b : HilbertBasis ℕ ℝ H) (hU : IsOpen U) (hstar : StarConvex ℝ a U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hx : x ∈ U) (k : ℕ) :
    hadamardCoordIntegral f b a k x =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (a + t • (x - a)), b k⟫_ℝ := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ gradient f (a + t • (x - a))) volume (0 : ℝ) 1 :=
    (continuousOn_gradient_line hU hstar hf hx).intervalIntegrable
  let L : H →L[ℝ] ℝ := InnerProductSpace.toDual ℝ H (b k)
  have hcomm := L.intervalIntegral_comp_comm hint
  simpa only [hadamardCoordIntegral, coord_apply, hadamardIntegral, L,
    InnerProductSpace.toDual_apply_apply, real_inner_comm] using hcomm.symm

/-- Fréchet $C^\infty$ smoothness of `hadamardIntegral f a` on any open star-convex neighborhood
$U$ of $a$. -/
theorem contDiffOn_hadamardIntegral {f : H → ℝ} {U : Set H} {a : H}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (hadamardIntegral f a) U := by
  intro x₀ hx₀
  obtain ⟨V, hV, hx₀V, _, hVtube⟩ := exists_isOpen_nhds_starConvex_tube hU hstar hx₀
  have hgrad : ContDiffOn ℝ (⊤ : ℕ∞) (gradient f) U :=
    contDiffOn_gradient_of_contDiffOn hU hf
  have hline : ContDiff ℝ (⊤ : ℕ∞) (fun p : H × ℝ ↦ a + p.2 • (p.1 - a)) :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (x : H) (t : ℝ) ↦ gradient f (a + t • (x - a)))
      (V ×ˢ uIcc (0 : ℝ) 1) := by
    refine hgrad.comp hline.contDiffOn fun p hp ↦ ?_
    rw [uIcc_of_le zero_le_one] at hp
    exact hVtube p.1 hp.1 p.2 hp.2
  have hparam : ContDiffOn ℝ (⊤ : ℕ∞) (hadamardIntegral f a) V :=
    hcomp.parametric_intervalIntegral hV
  exact (hparam.contDiffAt (hV.mem_nhds hx₀V)).contDiffWithinAt

/-- Coordinatewise $C^\infty$ smoothness of `hadamardIntegral f a` along any orthonormal basis
`b : HilbertBasis ℕ ℝ H`. -/
theorem isCoordSmoothOn_hadamardIntegral {f : H → ℝ} {U : Set H} {a : H}
    (b : HilbertBasis ℕ ℝ H) (hU : IsOpen U) (hstar : StarConvex ℝ a U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    IsCoordSmoothOn b (hadamardIntegral f a) U :=
  contDiffOn_isCoordSmoothOn (contDiffOn_hadamardIntegral hU hstar hf)

/-- Each coordinate function `hadamardCoordIntegral f b a k` is $C^\infty$ on `U`. -/
theorem contDiffOn_hadamardCoordIntegral {f : H → ℝ} {U : Set H} {a : H}
    (b : HilbertBasis ℕ ℝ H) (hU : IsOpen U) (hstar : StarConvex ℝ a U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (hadamardCoordIntegral f b a k) U :=
  isCoordSmoothOn_hadamardIntegral b hU hstar hf k

/-- Orthonormal-basis reconstruction $g(x) = \sum_{k=0}^\infty g_k(x)\,u_k$ (equation (231) of
`Hadamard_Lemma.tex`). -/
theorem hadamardIntegral_hasSum_basis (f : H → ℝ) (b : HilbertBasis ℕ ℝ H) (a x : H) :
    HasSum (fun k ↦ hadamardCoordIntegral f b a k x • b k) (hadamardIntegral f a x) :=
  hasSum_coord_smul b (hadamardIntegral f a x)

/-- Core identity of Hadamard's lemma: $f(x) = f(a) + \langle g(x), x - a \rangle$ for all
$x \in U$. -/
theorem hadamardIntegral_inner_sub {f : H → ℝ} {U : Set H} {a x : H}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hx : x ∈ U) :
    f x = f a + ⟪hadamardIntegral f a x, x - a⟫_ℝ := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (a + s • (x - a)))
        ⟪gradient f (a + t • (x - a)), x - a⟫_ℝ t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_comp_line hU hf a (x - a) (starConvex_line_mem hstar hx ht.1 ht.2)
  have hint_vec : IntervalIntegrable (fun t : ℝ ↦ gradient f (a + t • (x - a))) volume (0 : ℝ) 1 :=
    (continuousOn_gradient_line hU hstar hf hx).intervalIntegrable
  let L : H →L[ℝ] ℝ := InnerProductSpace.toDual ℝ H (x - a)
  have hint_scal : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f (a + t • (x - a)), x - a⟫_ℝ)
      volume (0 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (L.continuous.comp_continuousOn
      (continuousOn_gradient_line hU hstar hf hx)).congr fun t _ ↦ by
      simp [L, InnerProductSpace.toDual_apply_apply]
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint_scal
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero] at hftc
  have hcomm : ⟪hadamardIntegral f a x, x - a⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (a + t • (x - a)), x - a⟫_ℝ := by
    simpa only [hadamardIntegral, L, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      (L.intervalIntegral_comp_comm hint_vec).symm
  linarith

/-- Orthonormal-basis series identity for Hadamard's lemma:
$\sum_{k=0}^\infty \langle x - a, u_k \rangle g_k(x) = f(x) - f(a)$. -/
theorem hadamardCoordIntegral_hasSum {f : H → ℝ} {U : Set H} {a x : H}
    (b : HilbertBasis ℕ ℝ H) (hU : IsOpen U) (hstar : StarConvex ℝ a U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hx : x ∈ U) :
    HasSum (fun k ↦ coord b k (x - a) * hadamardCoordIntegral f b a k x) (f x - f a) := by
  let L : H →L[ℝ] ℝ := InnerProductSpace.toDual ℝ H (hadamardIntegral f a x)
  have hs := hasSum_continuousLinearMap_coord b L (x - a)
  have hinner : L (x - a) = f x - f a := by
    simp only [L, InnerProductSpace.toDual_apply_apply]
    linarith [hadamardIntegral_inner_sub hU hstar hf hx]
  simpa only [L, InnerProductSpace.toDual_apply_apply, coord_apply,
    hadamardCoordIntegral, hinner] using hs

/-- **Theorem 1 (`th:Hadamard-lemma-2`)**: Hadamard's lemma in a real separable Hilbert space
equipped with an orthonormal basis `b : HilbertBasis ℕ ℝ H`. For every $C^\infty$ function
$f : H \to \mathbb{R}$ on an open star-convex neighborhood $U$ of $a \in H$, there exists a
smooth mapping $g : H \to H$ on $U$ (both Fréchet $C^\infty$ and coordinatewise $C^\infty$)
such that $f(x) = f(a) + \langle g(x), x - a \rangle$ and
$f(x) - f(a) = \sum_{k=0}^\infty (x_k - a_k) g_k(x)$ for all $x \in U$. -/
theorem hadamard_lemma {f : H → ℝ} {U : Set H} {a : H} (b : HilbertBasis ℕ ℝ H)
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ g : H → H,
      ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
      IsCoordSmoothOn b g U ∧
      ∀ x ∈ U,
        f x = f a + ⟪g x, x - a⟫_ℝ ∧
        HasSum (fun k ↦ coord b k (x - a) * coord b k (g x)) (f x - f a) := by
  refine ⟨hadamardIntegral f a, contDiffOn_hadamardIntegral hU hstar hf,
    isCoordSmoothOn_hadamardIntegral b hU hstar hf, fun x hx ↦ ?_⟩
  exact ⟨hadamardIntegral_inner_sub hU hstar hf hx,
    hadamardCoordIntegral_hasSum b hU hstar hf hx⟩

/-- **Finite-dimensional Hadamard's Lemma (`th:Hadamard-lemma`)**: Specialization of
`hadamardIntegral` to a finite orthonormal basis `b : OrthonormalBasis (Fin n) ℝ H`, yielding
$f(x) = f(a) + \sum_{k=0}^{n-1} \langle x - a, u_k \rangle g_k(x)$ with smooth component
functions $g_k$ on $U$. -/
theorem hadamard_lemma_finDim {n : ℕ} {f : H → ℝ} {U : Set H} {a : H}
    (b : OrthonormalBasis (Fin n) ℝ H)
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∃ g : Fin n → H → ℝ,
      (∀ k : Fin n, ContDiffOn ℝ (⊤ : ℕ∞) (g k) U) ∧
      ∀ x ∈ U, f x = f a + ∑ k : Fin n, ⟪x - a, b k⟫_ℝ * g k x := by
  let g : Fin n → H → ℝ := fun k x ↦ ⟪hadamardIntegral f a x, b k⟫_ℝ
  refine ⟨g, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · exact ((InnerProductSpace.toDual ℝ H (b k)).contDiff.comp_contDiffOn
      (contDiffOn_hadamardIntegral hU hstar hf)).congr fun x _ ↦ by
      simp [g, real_inner_comm]
  · have hinner := hadamardIntegral_inner_sub hU hstar hf hx
    have hsum : ⟪hadamardIntegral f a x, x - a⟫_ℝ =
        ∑ k : Fin n, ⟪x - a, b k⟫_ℝ * g k x := by
      have hrepr : ∑ k : Fin n, b.repr (x - a) k • b k = x - a := b.sum_repr (x - a)
      conv_lhs => rw [← hrepr]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g, inner_smul_right, b.repr_apply_apply, real_inner_comm]
    linarith

/-- Specialization of Hadamard's lemma at the origin $a = 0$ for a globally smooth function
$f : H \to \mathbb{R}$. -/
theorem hadamard_lemma_zero {f : H → ℝ} (b : HilbertBasis ℕ ℝ H) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ g : H → H,
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      IsCoordSmoothOn b g univ ∧
      ∀ x : H,
        f x = f 0 + ⟪g x, x⟫_ℝ ∧
        HasSum (fun k ↦ coord b k x * coord b k (g x)) (f x - f 0) := by
  obtain ⟨g, hg, hcoord, hrepr⟩ :=
    hadamard_lemma b isOpen_univ (starConvex_univ (0 : H)) hf.contDiffOn
  refine ⟨g, contDiffOn_univ.mp hg, hcoord, fun x ↦ ?_⟩
  simpa only [sub_zero] using hrepr x (mem_univ x)

end HadamardLemma

end Papers.arxiv_2502_11249
