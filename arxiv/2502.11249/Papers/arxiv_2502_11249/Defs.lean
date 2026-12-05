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

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Preliminaries for Hadamard's Lemma in Separable Hilbert Spaces

Foundational definitions and analytic lemmas on real Hilbert spaces `H` equipped with a countable
orthonormal basis `b : HilbertBasis ℕ ℝ H`, corresponding to Section 2 (`Preliminaries`) of
Arian Bërdëllima, *Hadamard's lemma in separable Hilbert spaces* (`arXiv:2502.11249`).

## Main declarations

* `Papers.arxiv_2502_11249.coord`: $k$-th orthonormal basis coordinate $\langle x, u_k \rangle$.
* `Papers.arxiv_2502_11249.IsCoordSmoothOn`: coordinatewise $C^\infty$ smoothness of a
  mapping $g : H \to H$ on an open set $U \subseteq H$ along an orthonormal basis
  $(u_k)_{k \in \mathbb{N}}$.
* `Papers.arxiv_2502_11249.contDiffOn_isCoordSmoothOn`: Fréchet $C^\infty$ smoothness on $U$
  implies coordinatewise $C^\infty$ smoothness on $U$.
* `Papers.arxiv_2502_11249.exists_isOpen_nhds_starConvex_tube`: tube neighborhood lemma for
  line segments $t \mapsto a + t(x - a)$ inside an open star-convex neighborhood $U$ of $a$.
* `Papers.arxiv_2502_11249.hasDerivAt_iteratedFDeriv_apply_line`: directional derivative along
  lines $t \mapsto a + t v$ for `iteratedFDeriv ℝ j f`.
* `Papers.arxiv_2502_11249.hasSum_continuousLinearMap_coord` and
  `Papers.arxiv_2502_11249.hasSum_continuousMultilinearMap_step`: unconditional
  orthonormal-basis expansions for continuous linear and multilinear functionals on $H$.
* `Papers.arxiv_2502_11249.ell2NatHilbertBasis`: canonical orthonormal basis of
  $\ell^2(\mathbb{N})$.

## Source correspondence

* Section 2 (`Preliminaries`, lines 142–165 of `Hadamard_Lemma.tex`).

## Formalization Notes

None in Section 2; see `README.md#formalization-notes` for Section 4.2.
-/

@[expose] public section

namespace Papers.arxiv_2502_11249

open Set Topology Filter
open scoped InnerProductSpace

section Coordinates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `k`-th coordinate `⟪x, b k⟫_ℝ` of `x : H` with respect to an orthonormal basis
`b : HilbertBasis ℕ ℝ H`. -/
noncomputable def coord (b : HilbertBasis ℕ ℝ H) (k : ℕ) (x : H) : ℝ :=
  ⟪x, b k⟫_ℝ

@[simp]
theorem coord_apply (b : HilbertBasis ℕ ℝ H) (k : ℕ) (x : H) :
    coord b k x = ⟪x, b k⟫_ℝ :=
  rfl

theorem coord_eq_repr (b : HilbertBasis ℕ ℝ H) (k : ℕ) (x : H) :
    coord b k x = b.repr x k := by
  rw [coord_apply, real_inner_comm, b.repr_apply_apply]

/-- Coordinatewise `C^∞` smoothness on an open set `U ⊆ H` for a mapping `g : H → H` with respect
to an orthonormal basis `b : HilbertBasis ℕ ℝ H`: every coordinate function
`x ↦ ⟪g x, b k⟫_ℝ` is `ContDiffOn ℝ (⊤ : ℕ∞) · U`. -/
def IsCoordSmoothOn (b : HilbertBasis ℕ ℝ H) (g : H → H) (U : Set H) : Prop :=
  ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ ⟪g x, b k⟫_ℝ) U

@[simp]
theorem isCoordSmoothOn_iff (b : HilbertBasis ℕ ℝ H) (g : H → H) (U : Set H) :
    IsCoordSmoothOn b g U ↔ ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ ⟪g x, b k⟫_ℝ) U :=
  Iff.rfl

/-- Every Fréchet-smooth map `g : H → H` on `U` is coordinatewise smooth along any
orthonormal basis `b : HilbertBasis ℕ ℝ H`. -/
theorem contDiffOn_isCoordSmoothOn [CompleteSpace H] {b : HilbertBasis ℕ ℝ H} {g : H → H}
    {U : Set H} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) : IsCoordSmoothOn b g U := by
  intro k
  exact ((InnerProductSpace.toDual ℝ H (b k)).contDiff.comp_contDiffOn hg).congr fun x _ ↦ by
    simp [real_inner_comm]

/-- Reconstructing a vector `x : H` as an unconditionally convergent series along `b`. -/
theorem hasSum_coord_smul (b : HilbertBasis ℕ ℝ H) (x : H) :
    HasSum (fun k ↦ coord b k x • b k) x := by
  simpa only [coord_eq_repr] using b.hasSum_repr x

/-- Orthonormal basis expansion of a continuous linear functional `L : H →L[ℝ] ℝ`. -/
theorem hasSum_continuousLinearMap_coord (b : HilbertBasis ℕ ℝ H)
    (L : H →L[ℝ] ℝ) (y : H) :
    HasSum (fun k ↦ coord b k y * L (b k)) (L y) := by
  have h := (hasSum_coord_smul b y).mapL L
  simpa only [Function.comp_def, map_smul, smul_eq_mul] using h

/-- One-coordinate expansion of a continuous `(m + 1)`-multilinear functional `M` along `b`. -/
theorem hasSum_continuousMultilinearMap_step {m : ℕ} (b : HilbertBasis ℕ ℝ H)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ H) ℝ) (y : H) (tail : Fin m → H) :
    HasSum (fun k ↦ coord b k y * M (Fin.cons (b k) tail)) (M (Fin.cons y tail)) := by
  let L : H →L[ℝ] ℝ := M.toContinuousLinearMap (Fin.cons 0 tail) 0
  have hL : ∀ v : H, L v = M (Fin.cons v tail) := by
    intro v
    simp only [L, ContinuousMultilinearMap.toContinuousLinearMap_apply]
    congr 1
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  simpa only [hL] using hasSum_continuousLinearMap_coord b L y

end Coordinates

section StarConvexAndCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `U` is star-convex at `a`, then `a + t • (x - a) ∈ U` for every `x ∈ U` and `t ∈ [0, 1]`. -/
theorem starConvex_line_mem {U : Set H} {a x : H} (hstar : StarConvex ℝ a U) (hx : x ∈ U)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : a + t • (x - a) ∈ U := by
  have hmem := hstar hx (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  convert hmem using 1
  module

/-- Tube neighborhood around `[0, 1]` for an open star-convex neighborhood `U` of `a`:
every `x₀ ∈ U` admits an open neighborhood `V ⊆ U` such that `a + t • (x - a) ∈ U` for all
`x ∈ V` and `t ∈ [0, 1]`. -/
theorem exists_isOpen_nhds_starConvex_tube {U : Set H} {a x₀ : H}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hx₀ : x₀ ∈ U) :
    ∃ V : Set H, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, a + t • (x - a) ∈ U := by
  let φ : H × ℝ → H := fun p ↦ a + p.2 • (p.1 - a)
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hopen_pre : IsOpen {p : H × ℝ | φ p ∈ U} := hU.preimage hφ_cont
  have htube_sub : ({x₀} : Set H) ×ˢ Icc (0 : ℝ) 1 ⊆ {p : H × ℝ | φ p ∈ U} := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rw [mem_singleton_iff] at hx
    subst hx
    exact starConvex_line_mem hstar hx₀ ht.1 ht.2
  obtain ⟨W, K, hW, _, hx₀W, hIK, hWK⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen_pre htube_sub
  refine ⟨W ∩ U, hW.inter hU, ⟨hx₀W (mem_singleton x₀), hx₀⟩, inter_subset_right, ?_⟩
  intro x hx t ht
  exact hWK (mk_mem_prod hx.1 (hIK ht))

/-- The gradient `gradient f` of a `C^∞` function `f : H → ℝ` on an open set `U` is `C^∞` on `U`. -/
theorem contDiffOn_gradient_of_contDiffOn [CompleteSpace H] {f : H → ℝ} {U : Set H}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gradient f) U := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU le_rfl
  exact (InnerProductSpace.toDual ℝ H).symm.contDiff.comp_contDiffOn hfd

/-- For every `m : ℕ`, the `m`-th Fréchet derivative `iteratedFDeriv ℝ m f` of a `C^∞` function
`f : H → ℝ` on an open set `U` is `C^∞` on `U`. -/
theorem contDiffOn_iteratedFDeriv_of_contDiffOn {f : H → ℝ} {U : Set H}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ m f) U := by
  induction m with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ H ℝ).symm.contDiff.comp_contDiffOn hf
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ H) ℝ).symm.contDiff
      |>.comp_contDiffOn (ih.fderiv_of_isOpen hU le_rfl)

/-- Directional derivative along a line `t ↦ a + t • v` of the `j`-th Fréchet derivative
evaluated on `h : Fin j → H`. -/
theorem hasDerivAt_iteratedFDeriv_apply_line {f : H → ℝ} {U : Set H}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (j : ℕ)
    (a v : H) (h : Fin j → H) {t₀ : ℝ} (ht₀ : a + t₀ • v ∈ U) :
    HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ j f (a + t • v) h)
      (iteratedFDeriv ℝ (j + 1) f (a + t₀ • v) (Fin.cons v h)) t₀ := by
  have hdiff_j : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (a + t₀ • v) :=
    ((contDiffOn_iteratedFDeriv_of_contDiffOn hU hf j).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds ht₀)
  have hline : HasDerivAt (fun t : ℝ ↦ a + t • v) v t₀ := by
    have h0 : HasDerivAt (fun t : ℝ ↦ a + t • v) ((1 : ℝ) • v) t₀ :=
      ((hasDerivAt_id t₀).smul_const v).const_add a
    rwa [one_smul] at h0
  have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ j f (a + t • v))
      (fderiv ℝ (iteratedFDeriv ℝ j f) (a + t₀ • v) v) t₀ :=
    hdiff_j.hasFDerivAt.comp_hasDerivAt t₀ hline
  have heval : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ j f (a + t • v) h)
      ((fderiv ℝ (iteratedFDeriv ℝ j f) (a + t₀ • v) v) h) t₀ := by
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ H) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ H) ℝ h
    exact ev.hasFDerivAt.comp_hasDerivAt t₀ hcomp
  simpa only [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons] using heval

/-- Gateaux directional derivative of `f` along `t ↦ a + t • v` expressed via `gradient f`. -/
theorem hasDerivAt_comp_line [CompleteSpace H] {f : H → ℝ} {U : Set H}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (a v : H) {t₀ : ℝ} (ht₀ : a + t₀ • v ∈ U) :
    HasDerivAt (fun t : ℝ ↦ f (a + t • v))
      ⟪gradient f (a + t₀ • v), v⟫_ℝ t₀ := by
  have hdiff : DifferentiableAt ℝ f (a + t₀ • v) :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds ht₀)
  have hline : HasDerivAt (fun t : ℝ ↦ a + t • v) v t₀ := by
    have h0 : HasDerivAt (fun t : ℝ ↦ a + t • v) ((1 : ℝ) • v) t₀ :=
      ((hasDerivAt_id t₀).smul_const v).const_add a
    rwa [one_smul] at h0
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t₀ hline
  simpa only [Function.comp_def, gradient, InnerProductSpace.toDual_symm_apply] using hcomp

end StarConvexAndCalculus

section CanonicalWitness

/-- Canonical countable orthonormal basis on the separable real Hilbert space `ℓ²(ℕ, ℝ)`. -/
noncomputable def ell2NatHilbertBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

end CanonicalWitness

end Papers.arxiv_2502_11249
