module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Huang, Irene M. Gamba, Chi-Wang Shu, "A
   structure-preserving multiscale solver for particle-wave interaction in non-uniform
   magnetized plasmas", arXiv:2505.20210 (v1), https://arxiv.org/abs/2505.20210. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20210.KineticSystem
public import Papers.arxiv_2505_20210.LocalDGQ0

/-!
# Conservative Semi-Discrete Multiscale LDG Scheme

This module formalizes Sections 5.2–5.3 of Kun Huang, Irene M. Gamba, and Chi-Wang Shu,
*"A structure-preserving multiscale solver for particle-wave interaction in non-uniform
magnetized plasmas"* (`arXiv:2505.20210v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_20210.CutoffDiscretization`, `Papers.arxiv_2505_20210.ParticleTestSpace`,
  `Papers.arxiv_2505_20210.PlasmonTestSpace`: cut-off phase-space partitions and discrete
  test/trial spaces $\mathcal{G}_h$ and $\mathcal{N}_h$.
* `Papers.arxiv_2505_20210.particleInner`, `Papers.arxiv_2505_20210.plasmonInner`,
  `Papers.arxiv_2505_20210.discreteDirOpL`: cylindrical weighted inner products, slice-wise
  LDG momentum gradients, and discrete directional differential operator $\mathcal{L}_h$.
* `Papers.arxiv_2505_20210.semiDiscrete_mass_and_energy_conservation`,
  `Papers.arxiv_2505_20210.semiDiscrete_momentum_identity`,
  `Papers.arxiv_2505_20210.q0_discreteDPar_pz_interior_and_boundary`, and
  `Papers.arxiv_2505_20210.semiDiscrete_momentum_gaussian_boundary_bound`: semi-discrete weak
  scheme (Theorem 5), exact mass and energy conservation, exact algebraic momentum balance,
  and the $O(e^{-L^2})$ boundary estimate under Gaussian decay.
* `Papers.arxiv_2505_20210.ParticleProjSpec`, `Papers.arxiv_2505_20210.PlasmonProjSpec`:
  $L^2$ and discrete-gradient convergence conditions for $\Pi_{px, h}$ and $\Pi_{kx, h}$.

## Source correspondence

* Section 5.2 (`arXiv:2505.20210v1`, lines 640–680): `CutoffDiscretization`,
  `ParticleTestSpace`, `PlasmonTestSpace`.
* Section 5.3 (`arXiv:2505.20210v1`, lines 684–780): `ParticleProjSpec`, `PlasmonProjSpec`,
  `discreteDirOpL`, `SolvesSemiDiscreteScheme`, `semiDiscrete_mass_and_energy_conservation`,
  `semiDiscrete_momentum_identity`, `q0_discreteDPar_pz_interior_and_boundary`,
  `semiDiscrete_momentum_gaussian_boundary_bound`.

## Formalization Notes

* See `Papers.arxiv_2505_20210.MomentumErratum` (`semiDiscrete_momentum_powerLaw_counterexample`)
  regarding the unconditional $O(e^{-L^2})$ momentum decay claim in Theorem 5 (line 747) when
  only integrable cut-off tail decay is assumed without Gaussian boundary decay.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2505_20210

/-- Two-component Euclidean vector `(x, y)` in `ℝ²`. -/
def vec2CS (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

@[simp, grind =] theorem vec2CS_zero (x y : ℝ) : vec2CS x y 0 = x := by simp [vec2CS]
@[simp, grind =] theorem vec2CS_one (x y : ℝ) : vec2CS x y 1 = y := by simp [vec2CS]

/-! ### Section 5.2: Cut-Off Phase-Space Partitions and Discrete Spaces -/

/-- Cut-off domains and partitions for the multiscale scheme. -/
structure CutoffDiscretization where
  /-- Rectangular mesh `{R_p}` on `(p_∥, p_⊥)`. -/
  pMesh : RectMesh 2
  hpPerp_nonneg : 0 ≤ (pMesh.grid 1).nodes 0
  /-- 1D radial mesh `{R_x}` on `(0, R_max)`. -/
  rMesh : RectMesh 1
  hr_nonneg : 0 ≤ (rMesh.grid 0).nodes 0
  /-- Polynomial degree bounds `(α_1, α_1)` on momentum cells `R_p`. -/
  degP : Fin 2 → ℕ
  /-- Polynomial degree bound `α_2` on radial cells `R_x`. -/
  degR : Fin 1 → ℕ
  /-- Number of coarse trajectory bundles in the cut-off plasmon domain. -/
  numBundles : ℕ
  /-- Family `{S_q}` of pairwise disjoint measurable trajectory bundles in `Ω_{kx}^L`. -/
  bundles : Fin numBundles → Set PlasmonAxisymmCoord
  hbundles_meas : ∀ q, MeasurableSet (bundles q)
  hbundles_disj : Pairwise fun q₁ q₂ ↦ Disjoint (bundles q₁) (bundles q₂)
  hbundles_finVol : ∀ q, volume (bundles q) < ⊤
  hbundles_posVol : ∀ q, 0 < volume (bundles q)

/-- Combined 3D rectangular mesh `pMesh × rMesh` on `(p_∥, p_⊥, r)`. -/
def CutoffDiscretization.prMesh (D : CutoffDiscretization) : RectMesh 3 where
  N k := match k with
    | ⟨0, _⟩ => D.pMesh.N 0
    | ⟨1, _⟩ => D.pMesh.N 1
    | ⟨2, _⟩ => D.rMesh.N 0
  grid k := match k with
    | ⟨0, _⟩ => D.pMesh.grid 0
    | ⟨1, _⟩ => D.pMesh.grid 1
    | ⟨2, _⟩ => D.rMesh.grid 0

/-- Combined degree `(α_1, α_1, α_2)` on `(p_∥, p_⊥, r)`. -/
def CutoffDiscretization.prDeg (D : CutoffDiscretization) : Fin 3 → ℕ
  | ⟨0, _⟩ => D.degP 0
  | ⟨1, _⟩ => D.degP 1
  | ⟨2, _⟩ => D.degR 0

/-- Helper converting `(idxP, idxR)` cells to a 3D `CellIdx D.prMesh`. -/
def prCellIdx (D : CutoffDiscretization) (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) :
    CellIdx D.prMesh :=
  fun k ↦ match k with
    | ⟨0, _⟩ => idxP 0
    | ⟨1, _⟩ => idxP 1
    | ⟨2, _⟩ => idxR

@[simp, grind =] theorem prCellIdx_zero (D : CutoffDiscretization) (idxP : CellIdx D.pMesh)
    (idxR : Fin (D.rMesh.N 0)) : prCellIdx D idxP idxR 0 = idxP 0 := rfl

@[simp, grind =] theorem prCellIdx_one (D : CutoffDiscretization) (idxP : CellIdx D.pMesh)
    (idxR : Fin (D.rMesh.N 0)) : prCellIdx D idxP idxR 1 = idxP 1 := rfl

@[simp, grind =] theorem prCellIdx_two (D : CutoffDiscretization) (idxP : CellIdx D.pMesh)
    (idxR : Fin (D.rMesh.N 0)) : prCellIdx D idxP idxR 2 = idxR := rfl

/-- Particle discrete test/trial space $\mathcal{G}_h$:
broken piecewise polynomials `Q^{α_1}(R_p) × Q^{α_2}(R_x)` on `pMesh × rMesh`. -/
abbrev ParticleTestSpace (D : CutoffDiscretization) : Type :=
  BrokenQSpace D.prMesh D.prDeg

/-- Plasmon discrete test/trial space $\mathcal{N}_h$:
linear combinations `∑_q n_q 1_{S_q}` of trajectory-bundle indicator functions on `Ω_{kx}^L`. -/
abbrev PlasmonTestSpace (D : CutoffDiscretization) : Type :=
  Fin D.numBundles → ℝ

/-- Evaluate a plasmon discrete function `N_h ∈ \mathcal{N}_h` at `(k_r, q_φ, k_z, r)`. -/
noncomputable def PlasmonTestSpace.eval (D : CutoffDiscretization) (N_h : PlasmonTestSpace D)
    (y : PlasmonAxisymmCoord) : ℝ := by
  classical
  exact ∑ q : Fin D.numBundles, if y ∈ D.bundles q then N_h q else 0

theorem PlasmonTestSpace.eval_def (D : CutoffDiscretization) (N_h : PlasmonTestSpace D)
    (y : PlasmonAxisymmCoord) [∀ q, Decidable (y ∈ D.bundles q)] :
    N_h.eval D y = ∑ q : Fin D.numBundles, if y ∈ D.bundles q then N_h q else 0 := by
  classical
  simp only [eval]
  congr 1; ext q; split_ifs <;> rfl

/-- Unit indicator basis function `η_q ∈ \mathcal{N}_h` supported on trajectory bundle `S_q`. -/
def PlasmonTestSpace.basis (D : CutoffDiscretization) (q : Fin D.numBundles) :
    PlasmonTestSpace D :=
  fun s ↦ if s = q then 1 else 0

@[simp, grind =] theorem PlasmonTestSpace.basis_apply (D : CutoffDiscretization)
    (q s : Fin D.numBundles) :
    PlasmonTestSpace.basis D q s = if s = q then 1 else 0 := rfl

@[simp, grind =] theorem PlasmonTestSpace.eval_basis (D : CutoffDiscretization)
    (q : Fin D.numBundles) (y : PlasmonAxisymmCoord) [Decidable (y ∈ D.bundles q)] :
    (PlasmonTestSpace.basis D q).eval D y = if y ∈ D.bundles q then 1 else 0 := by
  classical
  simp only [eval, basis]
  rw [Finset.sum_eq_single q]
  · split_ifs <;> simp_all
  · intro s _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp, grind =] theorem PlasmonTestSpace.eval_add (D : CutoffDiscretization)
    (N₁ N₂ : PlasmonTestSpace D) (y : PlasmonAxisymmCoord) :
    (N₁ + N₂).eval D y = N₁.eval D y + N₂.eval D y := by
  classical
  simp only [eval, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> ring

@[simp, grind =] theorem PlasmonTestSpace.eval_smul (D : CutoffDiscretization)
    (c : ℝ) (N_h : PlasmonTestSpace D) (y : PlasmonAxisymmCoord) :
    (c • N_h).eval D y = c * N_h.eval D y := by
  classical
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs <;> ring

@[simp, grind =] theorem PlasmonTestSpace.eval_zero (D : CutoffDiscretization)
    (y : PlasmonAxisymmCoord) :
    (0 : PlasmonTestSpace D).eval D y = 0 := by
  classical simp [eval]

/-- Cylindrical `2π p_⊥`-weighted `(p_∥, p_⊥, r)` particle pairing `(φ, ψ)_{px}` over
`D.prMesh` (`2π p_⊥ dp_∥ dp_⊥ dr`). -/
noncomputable def particleInner (D : CutoffDiscretization) (φ ψ : ParticleTestSpace D) : ℝ :=
  ∑ idx : CellIdx D.prMesh, ∫ x in D.prMesh.cell idx,
    2 * Real.pi * x 1 * φ.evalCell idx x * ψ.evalCell idx x

theorem particleInner_def (D : CutoffDiscretization) (φ ψ : ParticleTestSpace D) :
    particleInner D φ ψ =
      ∑ idx : CellIdx D.prMesh, ∫ x in D.prMesh.cell idx,
        2 * Real.pi * x 1 * φ.evalCell idx x * ψ.evalCell idx x := rfl

/-- Plasmon `L^2(\Omega_{kx}^L)` inner product `(η, ζ)_{kx}` over trajectory bundles. -/
noncomputable def plasmonInner (D : CutoffDiscretization) (η ζ : PlasmonTestSpace D) : ℝ :=
  ∑ q : Fin D.numBundles, η q * ζ q * (volume (D.bundles q)).toReal

theorem plasmonInner_def (D : CutoffDiscretization) (η ζ : PlasmonTestSpace D) :
    plasmonInner D η ζ =
      ∑ q : Fin D.numBundles, η q * ζ q * (volume (D.bundles q)).toReal := rfl

/-- Equivalence between `plasmonInner D η ζ` and the Lebesgue integral over `⋃ q, S_q`. -/
theorem plasmonInner_eq_integral (D : CutoffDiscretization) (η ζ : PlasmonTestSpace D) :
    plasmonInner D η ζ =
      ∫ y in ⋃ q : Fin D.numBundles, D.bundles q, η.eval D y * ζ.eval D y := by
  classical
  have hmeas : ∀ q : Fin D.numBundles, MeasurableSet (D.bundles q) := D.hbundles_meas
  have hdisj :
      (↑(Finset.univ : Finset (Fin D.numBundles)) : Set (Fin D.numBundles)).PairwiseDisjoint
        D.bundles :=
    fun q₁ _ q₂ _ hne ↦ D.hbundles_disj hne
  have hunion : (⋃ q : Fin D.numBundles, D.bundles q) =
      ⋃ q ∈ (Finset.univ : Finset (Fin D.numBundles)), D.bundles q := by simp
  rw [hunion, integral_biUnion_finset Finset.univ (fun q _ ↦ hmeas q) hdisj]
  · rw [plasmonInner_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hpt : ∀ y ∈ D.bundles q, η.eval D y * ζ.eval D y = η q * ζ q := by
      intro y hy
      have hev : ∀ f : PlasmonTestSpace D, f.eval D y = f q := fun f ↦ by
        simp only [PlasmonTestSpace.eval]
        rw [Finset.sum_eq_single q (fun s _ hne ↦ by
          rw [ite_eq_right (Set.disjoint_left.mp (D.hbundles_disj hne.symm) hy)])
          (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left hy]
      rw [hev η, hev ζ]
    rw [setIntegral_congr_fun (hmeas q) hpt, setIntegral_const, smul_eq_mul, Measure.real_def]
    ring
  · intro q _
    have hpt : Set.EqOn (fun y ↦ η.eval D y * ζ.eval D y) (fun _ ↦ η q * ζ q) (D.bundles q) := by
      intro y hy
      have hev : ∀ f : PlasmonTestSpace D, f.eval D y = f q := fun f ↦ by
        simp only [PlasmonTestSpace.eval]
        rw [Finset.sum_eq_single q (fun s _ hne ↦ by
          rw [ite_eq_right (Set.disjoint_left.mp (D.hbundles_disj hne.symm) hy)])
          (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left hy]
      change η.eval D y * ζ.eval D y = η q * ζ q
      rw [hev η, hev ζ]
    exact (integrableOn_const (D.hbundles_finVol q).ne).congr_fun hpt.symm (hmeas q)

/-! ### Section 5.3: Projection Specs, Discrete Operator `L_h`, and Conservation Laws -/

/-- Projection operator specification for `\Pi_{px, h}` onto `\mathcal{G}_h`. -/
structure ParticleProjSpec (Ω_px : Set (EuclideanSpace ℝ (Fin 3)))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Proj : ℕ → (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (DiscGrad : ℕ → (EuclideanSpace ℝ (Fin 3) → ℝ) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) : Prop where
  l2_conv : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ, MemLp g 2 (volume.restrict Ω_px) →
    Tendsto (fun h ↦ eLpNorm (fun x ↦ Proj h g x - g x) 2 (volume.restrict Ω_px)) atTop (𝓝 0)
  grad_E_conv : Tendsto (fun h ↦
      ∫ x in Ω_px, ‖DiscGrad h (Proj h E) x -
        WithLp.toLp 2 ![fderiv ℝ E x (EuclideanSpace.single 0 1),
          fderiv ℝ E x (EuclideanSpace.single 1 1)]‖ ^ 2) atTop (𝓝 0)

/-- Projection operator specification for `\Pi_{kx, h}` onto `\mathcal{N}_h`. -/
structure PlasmonProjSpec (Ω_kx : Set PlasmonAxisymmCoord)
    (inKerT : (PlasmonAxisymmCoord → ℝ) → Prop)
    (Proj : ℕ → (PlasmonAxisymmCoord → ℝ) → PlasmonAxisymmCoord → ℝ) : Prop where
  l2_conv : ∀ ξ : PlasmonAxisymmCoord → ℝ, inKerT ξ → MemLp ξ 2 (volume.restrict Ω_kx) →
    Tendsto (fun h ↦ eLpNorm (fun y ↦ Proj h ξ y - ξ y) 2 (volume.restrict Ω_kx)) atTop (𝓝 0)

/-- Exact discrete `r`-slice restriction of `φ ∈ ParticleTestSpace D` onto `(p_∥, p_⊥)` at fixed
radius `r` inside radial cell `idxR : Fin (D.rMesh.N 0)`. -/
noncomputable def ParticleTestSpace.sliceAtR (D : CutoffDiscretization)
    (φ : ParticleTestSpace D) (idxR : Fin (D.rMesh.N 0)) (r : ℝ) :
    BrokenQSpace D.pMesh D.degP where
  cellPoly idxP :=
    ⟨MvPolynomial.eval₂ MvPolynomial.C
        (fun k : Fin 3 ↦ match k with
          | ⟨0, _⟩ => MvPolynomial.X 0
          | ⟨1, _⟩ => MvPolynomial.X 1
          | ⟨2, _⟩ => MvPolynomial.C r)
        (φ.cellPoly (prCellIdx D idxP idxR)).1, by
      rw [mem_QPoly_iff]
      let p : MvPolynomial (Fin 3) ℝ := (φ.cellPoly (prCellIdx D idxP idxR)).1
      let g : Fin 3 → MvPolynomial (Fin 2) ℝ := fun k ↦ match k with
        | ⟨0, _⟩ => MvPolynomial.X 0
        | ⟨1, _⟩ => MvPolynomial.X 1
        | ⟨2, _⟩ => MvPolynomial.C r
      have hdeg_p := mem_QPoly_iff.mp (φ.cellPoly (prCellIdx D idxP idxR)).2
      intro α hα j
      change α ∈ (MvPolynomial.eval₂ MvPolynomial.C g p).support at hα
      rw [MvPolynomial.eval₂_eq'] at hα
      have hcoeff : (∑ s ∈ p.support,
          MvPolynomial.C (p.coeff s) * ∏ k : Fin 3, g k ^ s k).coeff α ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hα
      rw [MvPolynomial.coeff_sum] at hcoeff
      obtain ⟨s, hs, hsnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
      have hprod : (∏ k : Fin 3, g k ^ s k) =
          MvPolynomial.C (r ^ s 2) *
            MvPolynomial.monomial (Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)) 1 := by
        rw [Fin.prod_univ_three]
        simp only [g, ← MvPolynomial.C_pow, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
        exact mul_comm _ _
      rw [hprod, ← mul_assoc, ← MvPolynomial.C_mul, MvPolynomial.C_mul_monomial] at hsnz
      have hcoeff_eq : α = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        by_contra hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)] at hsnz
        exact hsnz rfl
      subst hcoeff_eq
      fin_cases j
      · simpa [CutoffDiscretization.prDeg] using hdeg_p s hs 0
      · simpa [CutoffDiscretization.prDeg] using hdeg_p s hs 1⟩

@[simp, grind =] theorem ParticleTestSpace.evalCell_sliceAtR (D : CutoffDiscretization)
    (φ : ParticleTestSpace D) (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0))
    (pPar pPerp r : ℝ) :
    (φ.sliceAtR D idxR r).evalCell idxP (vec2CS pPar pPerp) =
      φ.evalCell (prCellIdx D idxP idxR)
        (WithLp.toLp 2 (fun k : Fin 3 ↦ match k with
          | ⟨0, _⟩ => pPar
          | ⟨1, _⟩ => pPerp
          | ⟨2, _⟩ => r)) := by
  simp only [sliceAtR, BrokenQSpace.evalCell_def, MvPolynomial.eval_eval₂]
  have heq : (fun s : Fin 3 ↦ (MvPolynomial.eval (vec2CS pPar pPerp).ofLp)
      (match s with
        | ⟨0, _⟩ => MvPolynomial.X 0
        | ⟨1, _⟩ => MvPolynomial.X 1
        | ⟨2, _⟩ => MvPolynomial.C r)) =
      (WithLp.toLp 2 (fun k : Fin 3 ↦ match k with
        | ⟨0, _⟩ => pPar
        | ⟨1, _⟩ => pPerp
        | ⟨2, _⟩ => r)).ofLp := by
    ext k
    fin_cases k <;> simp [vec2CS]
  rw [heq]
  have hid : (MvPolynomial.eval (vec2CS pPar pPerp).ofLp).comp MvPolynomial.C = RingHom.id ℝ := by
    ext a
    simp
  rw [hid]
  rfl

@[simp, grind =] theorem ParticleTestSpace.sliceAtR_cellPoly_val (D : CutoffDiscretization)
    (φ : ParticleTestSpace D) (idxR : Fin (D.rMesh.N 0)) (r : ℝ) (idxP : CellIdx D.pMesh) :
    ((ParticleTestSpace.sliceAtR D φ idxR r).cellPoly idxP).1 =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun k : Fin 3 ↦ match k with
          | ⟨0, _⟩ => MvPolynomial.X (0 : Fin 2)
          | ⟨1, _⟩ => MvPolynomial.X (1 : Fin 2)
          | ⟨2, _⟩ => MvPolynomial.C r)
        (φ.cellPoly (prCellIdx D idxP idxR)).1 := rfl

/-- Slice-by-slice cylindrical LDG discrete gradient in `(p_∥, p_⊥)` on `D.pMesh`. -/
noncomputable def discreteGradMomentumSlice (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (g_h : ParticleTestSpace D)
    (idxR : Fin (D.rMesh.N 0)) (r : ℝ) : BrokenVecQSpace D.pMesh D.degP :=
  cylindricalDiscreteGradD D.pMesh D.hpPerp_nonneg D.degP u
    (ParticleTestSpace.sliceAtR D g_h idxR r)

theorem discreteGradMomentumSlice_def (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (g_h : ParticleTestSpace D)
    (idxR : Fin (D.rMesh.N 0)) (r : ℝ) :
    discreteGradMomentumSlice D u g_h idxR r =
      cylindricalDiscreteGradD D.pMesh D.hpPerp_nonneg D.degP u
        (ParticleTestSpace.sliceAtR D g_h idxR r) := rfl

/-- Parallel discrete derivative `(\partial_{\parallel, h} g_h)`. -/
noncomputable def discreteDPar (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (g_h : ParticleTestSpace D) (idxP : CellIdx D.pMesh)
    (idxR : Fin (D.rMesh.N 0)) (pPar pPerp r : ℝ) : ℝ :=
  (B r / |B r|) *
    ((discreteGradMomentumSlice D u g_h idxR r 0).evalCell idxP (vec2CS pPar pPerp))

theorem discreteDPar_def (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (g_h : ParticleTestSpace D) (idxP : CellIdx D.pMesh)
    (idxR : Fin (D.rMesh.N 0)) (pPar pPerp r : ℝ) :
    discreteDPar D u B g_h idxP idxR pPar pPerp r =
      (B r / |B r|) *
        ((discreteGradMomentumSlice D u g_h idxR r 0).evalCell idxP (vec2CS pPar pPerp)) := rfl

/-- Perpendicular discrete derivative `(\partial_{\perp, h} g_h)`. -/
noncomputable def discreteDPerp (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (g_h : ParticleTestSpace D) (idxP : CellIdx D.pMesh)
    (idxR : Fin (D.rMesh.N 0)) (pPar pPerp r : ℝ) : ℝ :=
  ((discreteGradMomentumSlice D u g_h idxR r 1).evalCell idxP (vec2CS pPar pPerp))

theorem discreteDPerp_def (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (g_h : ParticleTestSpace D) (idxP : CellIdx D.pMesh)
    (idxR : Fin (D.rMesh.N 0)) (pPar pPerp r : ℝ) :
    discreteDPerp D u g_h idxP idxR pPar pPerp r =
      ((discreteGradMomentumSlice D u g_h idxR r 1).evalCell idxP (vec2CS pPar pPerp)) := rfl

/-- Discrete directional differential operator $\mathcal{L}_h$:
$$\mathcal{L}_h g_h \coloneqq k_{\parallel, h} (\partial_{\perp, h} E_h) \frac{p}{p_\perp}
  (\partial_{\parallel, h} g_h) + \bigl(\omega_h - k_{\parallel, h}
  (\partial_{\parallel, h} E_h)\bigr) \frac{p}{p_\perp} (\partial_{\perp, h} g_h).$$ -/
noncomputable def discreteDirOpL (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (g_h : ParticleTestSpace D) (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0))
    (pPar pPerp : ℝ) (y : PlasmonAxisymmCoord) : ℝ :=
  let r := y.2.2.2
  let p := Real.sqrt (pPar ^ 2 + pPerp ^ 2)
  let kPar := kPar_h.eval D y
  let omega := omega_h.eval D y
  kPar * discreteDPerp D u E_h idxP idxR pPar pPerp r * (p / pPerp) *
      discreteDPar D u B g_h idxP idxR pPar pPerp r +
    (omega - kPar * discreteDPar D u B E_h idxP idxR pPar pPerp r) * (p / pPerp) *
      discreteDPerp D u g_h idxP idxR pPar pPerp r

theorem discreteDirOpL_def (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (g_h : ParticleTestSpace D) (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0))
    (pPar pPerp : ℝ) (y : PlasmonAxisymmCoord) :
    discreteDirOpL D u B kPar_h omega_h E_h g_h idxP idxR pPar pPerp y =
      let r := y.2.2.2
      let p := Real.sqrt (pPar ^ 2 + pPerp ^ 2)
      let kPar := kPar_h.eval D y
      let omega := omega_h.eval D y
      kPar * discreteDPerp D u E_h idxP idxR pPar pPerp r * (p / pPerp) *
          discreteDPar D u B g_h idxP idxR pPar pPerp r +
        (omega - kPar * discreteDPar D u B E_h idxP idxR pPar pPerp r) * (p / pPerp) *
          discreteDPerp D u g_h idxP idxR pPar pPerp r := rfl

private theorem cylindricalDivPairing_eq {deg : Fin 2 → ℕ} (M : RectMesh 2)
    (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) :
    cylindricalDivPairing M φ V =
      ∑ idx : CellIdx M, ∫ x in M.cell idx,
        2 * Real.pi * φ.evalCell idx x *
          (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
            x 1 * (V 1).gradCell idx 1 x) := rfl

private theorem cylindricalFluxPairingF_eq {deg : Fin 2 → ℕ} (M : RectMesh 2)
    (u : EuclideanSpace ℝ (Fin 2)) (φ : BrokenQSpace M deg) (V : BrokenVecQSpace M deg) :
    cylindricalFluxPairingF M u φ V =
      ∑ idx : CellIdx M, ∑ k : Fin 2, ∑ side : FaceSide,
        RectMesh.faceSign side *
          ∫ y in M.faceDomain idx k,
            2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 *
              altFluxF M u φ idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
              (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) := rfl

private theorem gradCell_eq {d : ℕ} {M : RectMesh d} {deg : Fin d → ℕ}
    (φ : BrokenQSpace M deg) (idx : CellIdx M) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    φ.gradCell idx k x = MvPolynomial.eval x.ofLp (MvPolynomial.pderiv k (φ.cellPoly idx).1) := rfl

private theorem const_cellPoly_val_eq {d : ℕ} (M : RectMesh d) (deg : Fin d → ℕ)
    (c : ℝ) (idx : CellIdx M) :
    ((BrokenQSpace.const M deg c).cellPoly idx).1 = MvPolynomial.C c := rfl

private theorem cylindricalDiscreteGradD_const_zero (M : RectMesh 2)
    (hp₀ : 0 ≤ (M.grid 1).nodes 0) (deg : Fin 2 → ℕ) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    cylindricalDiscreteGradD M hp₀ deg u (BrokenQSpace.const M deg c) = 0 := by
  have hspec := cylindricalDiscreteGradD_spec M hp₀ deg u (BrokenQSpace.const M deg c)
  have hrhs0 : ∀ V : BrokenVecQSpace M deg,
      cylindricalBrokenVecL2Inner M
        (cylindricalDiscreteGradD M hp₀ deg u (BrokenQSpace.const M deg c)) V = 0 := by
    intro V
    rw [hspec]
    have hdiv : cylindricalDivPairing M (BrokenQSpace.const M deg c) V =
        ∑ idx : CellIdx M, ∫ x in M.cell idx,
          2 * Real.pi * c *
            (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
              x 1 * (V 1).gradCell idx 1 x) := by
      rw [cylindricalDivPairing_eq]
      refine Finset.sum_congr rfl fun idx _ ↦
        setIntegral_congr_fun (M.measurableSet_cell idx) fun x _ ↦ ?_
      simp [BrokenQSpace.evalCell_const]
    have hflux : cylindricalFluxPairingF M u (BrokenQSpace.const M deg c) V =
        ∑ idx : CellIdx M, ∑ k : Fin 2, ∑ side : FaceSide,
          RectMesh.faceSign side *
            ∫ y in M.faceDomain idx k,
              2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 * c *
                (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) := by
      rw [cylindricalFluxPairingF_eq]
      refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun side _ ↦ congrArg (RectMesh.faceSign side * ·) ?_
      have hmeas_face : MeasurableSet (M.faceDomain idx k) := by
        rw [RectMesh.faceDomain_def]
        exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
      refine setIntegral_congr_fun hmeas_face fun y _ ↦ ?_
      have halt : altFluxF M u (BrokenQSpace.const M deg c) idx k side
          (RectMesh.slicePoint k (M.faceCoord idx k side) y) = c := by
        rw [altFluxF_def]
        split_ifs <;> simp [BrokenQSpace.evalCell_const]
      rw [halt]
    have hibp : cylindricalDivPairing M (BrokenQSpace.const M deg c) V =
        cylindricalFluxPairingF M u (BrokenQSpace.const M deg c) V := by
      rw [hdiv, hflux]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      let pPerpDeg : Fin 2 → ℕ := fun k ↦ if k = 1 then 1 else 0
      let deg' : Fin 2 → ℕ := fun k ↦ max (deg k) (pPerpDeg k) + 1
      let pPerpPoly : BrokenQSpace M deg' :=
        ⟨fun _ ↦ ⟨MvPolynomial.X 1, by
          rw [mem_QPoly_iff]
          intro α hα k
          have hmem := MvPolynomial.mem_support_iff.mp hα
          have hα1 : α = Finsupp.single 1 1 := by
            by_contra hne
            rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)] at hmem
            exact hmem rfl
          subst hα1
          fin_cases k <;> simp [deg', pPerpDeg]⟩⟩
      let castV : ∀ k : Fin 2, BrokenQSpace M deg' := fun k ↦
        ⟨fun i ↦ ⟨((V k).cellPoly i).1, by
          rw [mem_QPoly_iff]
          intro α hα j
          exact le_trans (mem_QPoly_iff.mp ((V k).cellPoly i).2 α hα j)
            (le_trans (le_max_left _ _) (Nat.le_succ _))⟩⟩
      have hibp0 := cell_ibp_coord M idx 0 pPerpPoly (castV 0)
      have hibp1 := cell_ibp_coord M idx 1 pPerpPoly (castV 1)
      have hp_eval : ∀ x, pPerpPoly.evalCell idx x = x 1 := fun x ↦ by
        simp [pPerpPoly, BrokenQSpace.evalCell_def]
      have hp_g0 : ∀ x, pPerpPoly.gradCell idx 0 x = 0 := fun x ↦ by
        rw [gradCell_eq]; simp [pPerpPoly, MvPolynomial.pderiv_X]
      have hp_g1 : ∀ x, pPerpPoly.gradCell idx 1 x = 1 := fun x ↦ by
        rw [gradCell_eq]; simp [pPerpPoly, MvPolynomial.pderiv_X]
      have hc_ev : ∀ k x, (castV k).evalCell idx x = (V k).evalCell idx x := fun _ _ ↦ rfl
      have hc_gr : ∀ k j x, (castV k).gradCell idx j x = (V k).gradCell idx j x :=
        fun _ _ _ ↦ rfl
      simp_rw [hp_eval, hp_g0, hp_g1, hc_ev, hc_gr, zero_mul, zero_add, one_mul] at hibp0 hibp1
      have hLHS : (∫ x in M.cell idx,
            2 * Real.pi * c *
              (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
                x 1 * (V 1).gradCell idx 1 x)) =
          (2 * Real.pi * c) *
            ((∫ x in M.cell idx, x 1 * (V 0).gradCell idx 0 x) +
              (∫ x in M.cell idx, ((V 1).evalCell idx x + x 1 * (V 1).gradCell idx 1 x))) := by
        have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * c *
              (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
                x 1 * (V 1).gradCell idx 1 x)) =
            fun x ↦ (2 * Real.pi * c) *
              (x 1 * (V 0).gradCell idx 0 x +
                ((V 1).evalCell idx x + x 1 * (V 1).gradCell idx 1 x)) := funext fun _ ↦ by ring
        rw [hcongr, integral_const_mul]
        congr 1
        exact integral_add
          (integrableOn_cell_of_continuous M idx
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul (continuous_mvPoly_eval_eucl _)))
          (integrableOn_cell_of_continuous M idx
            ((continuous_mvPoly_eval_eucl _).add
              ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul (continuous_mvPoly_eval_eucl _))))
      have hRHS : (∑ k : Fin 2, ∑ side : FaceSide,
            RectMesh.faceSign side *
              ∫ y in M.faceDomain idx k,
                2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 * c *
                  (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) =
          (2 * Real.pi * c) *
            (((∫ y in M.faceDomain idx 0,
                RectMesh.slicePoint 0 ((M.grid 0).upper (idx 0)) y 1 *
                  (V 0).evalCell idx (RectMesh.slicePoint 0 ((M.grid 0).upper (idx 0)) y)) -
              (∫ y in M.faceDomain idx 0,
                RectMesh.slicePoint 0 ((M.grid 0).lower (idx 0)) y 1 *
                  (V 0).evalCell idx (RectMesh.slicePoint 0 ((M.grid 0).lower (idx 0)) y))) +
             ((∫ y in M.faceDomain idx 1,
                RectMesh.slicePoint 1 ((M.grid 1).upper (idx 1)) y 1 *
                  (V 1).evalCell idx (RectMesh.slicePoint 1 ((M.grid 1).upper (idx 1)) y)) -
              (∫ y in M.faceDomain idx 1,
                RectMesh.slicePoint 1 ((M.grid 1).lower (idx 1)) y 1 *
                  (V 1).evalCell idx (RectMesh.slicePoint 1 ((M.grid 1).lower (idx 1)) y)))) := by
        rw [Fin.sum_univ_two]
        have hside : ∀ k : Fin 2,
            (∑ side : FaceSide,
              RectMesh.faceSign side *
                ∫ y in M.faceDomain idx k,
                  2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 * c *
                    (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) =
            (2 * Real.pi * c) *
              ((∫ y in M.faceDomain idx k,
                  RectMesh.slicePoint k ((M.grid k).upper (idx k)) y 1 *
                    (V k).evalCell idx (RectMesh.slicePoint k ((M.grid k).upper (idx k)) y)) -
                (∫ y in M.faceDomain idx k,
                  RectMesh.slicePoint k ((M.grid k).lower (idx k)) y 1 *
                    (V k).evalCell idx (RectMesh.slicePoint k ((M.grid k).lower (idx k)) y))) := by
          intro k
          have huniv : (Finset.univ : Finset FaceSide) = {.lower, .upper} := rfl
          rw [huniv, Finset.sum_pair (by decide)]
          have hpt : ∀ side : FaceSide,
              (fun y ↦ 2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 * c *
                  (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) =
              fun y ↦ (2 * Real.pi * c) *
                (RectMesh.slicePoint k (M.faceCoord idx k side) y 1 *
                  (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) :=
            fun _ ↦ funext fun _ ↦ by ring
          simp_rw [hpt, integral_const_mul, RectMesh.faceSign_lower, RectMesh.faceSign_upper,
            RectMesh.faceCoord_lower, RectMesh.faceCoord_upper]
          ring
        rw [hside 0, hside 1]
        ring
      rw [hLHS, hRHS, hibp0, hibp1]
    rw [hibp]; ring
  have hzero : cylindricalBrokenVecL2Inner M
      (cylindricalDiscreteGradD M hp₀ deg u (BrokenQSpace.const M deg c))
      (cylindricalDiscreteGradD M hp₀ deg u (BrokenQSpace.const M deg c)) = 0 :=
    hrhs0 _
  exact (cylindricalBrokenVecL2Inner_self_eq_zero_iff M hp₀ _).mp hzero

/-- `discreteDirOpL` vanishes identically on constant particle test functions. -/
theorem discreteDirOpL_const (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (c : ℝ) (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0))
    (pPar pPerp : ℝ) (y : PlasmonAxisymmCoord) :
    discreteDirOpL D u B kPar_h omega_h E_h (BrokenQSpace.const D.prMesh D.prDeg c)
      idxP idxR pPar pPerp y = 0 := by
  have hslice_const :
      ParticleTestSpace.sliceAtR D (BrokenQSpace.const D.prMesh D.prDeg c) idxR y.2.2.2 =
        BrokenQSpace.const D.pMesh D.degP c := by
    refine BrokenQSpace.ext (funext fun idxP' ↦ Subtype.ext ?_)
    rw [ParticleTestSpace.sliceAtR_cellPoly_val, const_cellPoly_val_eq, const_cellPoly_val_eq,
      MvPolynomial.eval₂_C]
  have hgrad0 : discreteGradMomentumSlice D u (BrokenQSpace.const D.prMesh D.prDeg c) idxR
      y.2.2.2 = 0 := by
    rw [discreteGradMomentumSlice, hslice_const]
    exact cylindricalDiscreteGradD_const_zero D.pMesh D.hpPerp_nonneg D.degP u c
  simp only [discreteDirOpL, discreteDPar, discreteDPerp, hgrad0]
  simp

private theorem continuous_slicePoint_local (k : Fin 2) (s : ℝ) :
    Continuous (fun y : {j : Fin 2 // j ≠ k} → ℝ ↦ RectMesh.slicePoint k s y) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  by_cases h : j = k
  · subst h; simpa using continuous_const
  · simpa [h] using continuous_apply (⟨j, h⟩ : {i : Fin 2 // i ≠ k})

private theorem continuous_slice_altFluxF_add (M : RectMesh 2) {deg : Fin 2 → ℕ}
    (u : EuclideanSpace ℝ (Fin 2)) (f : BrokenQSpace M deg)
    (idx : CellIdx M) (k : Fin 2) (side : FaceSide) (s : ℝ) :
    Continuous (fun y : {j : Fin 2 // j ≠ k} → ℝ ↦
      altFluxF M u f idx k side (RectMesh.slicePoint k s y)) := by
  simp only [altFluxF_def]
  split_ifs
  · exact (continuous_mvPoly_eval_eucl _).comp (continuous_slicePoint_local k s)
  · exact (continuous_mvPoly_eval_eucl _).comp (continuous_slicePoint_local k s)

private theorem cylindricalDiscreteGradD_add_eq (M : RectMesh 2)
    (hp₀ : 0 ≤ (M.grid 1).nodes 0) (deg : Fin 2 → ℕ) (u : EuclideanSpace ℝ (Fin 2))
    (f g : BrokenQSpace M deg) :
    cylindricalDiscreteGradD M hp₀ deg u (f + g) =
      cylindricalDiscreteGradD M hp₀ deg u f + cylindricalDiscreteGradD M hp₀ deg u g := by
  apply (cylindricalVecRieszEquiv M hp₀ deg).injective
  rw [map_add]
  refine LinearMap.ext fun V ↦ ?_
  rw [LinearMap.add_apply]
  change cylindricalBrokenVecL2Inner M (cylindricalDiscreteGradD M hp₀ deg u (f + g)) V =
    cylindricalBrokenVecL2Inner M (cylindricalDiscreteGradD M hp₀ deg u f) V +
      cylindricalBrokenVecL2Inner M (cylindricalDiscreteGradD M hp₀ deg u g) V
  rw [cylindricalDiscreteGradD_spec, cylindricalDiscreteGradD_spec, cylindricalDiscreteGradD_spec]
  have hdiv : cylindricalDivPairing M (f + g) V =
      cylindricalDivPairing M f V + cylindricalDivPairing M g V := by
    simp only [cylindricalDivPairing_eq, BrokenQSpace.evalCell_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hpt : (fun x ↦ 2 * Real.pi * (f.evalCell idx x + g.evalCell idx x) *
          (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
            x 1 * (V 1).gradCell idx 1 x)) =
        fun x ↦ 2 * Real.pi * f.evalCell idx x *
            (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
              x 1 * (V 1).gradCell idx 1 x) +
          2 * Real.pi * g.evalCell idx x *
            (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
              x 1 * (V 1).gradCell idx 1 x) := funext fun _ ↦ by ring
    rw [hpt]
    exact integral_add
      (integrableOn_cell_of_continuous M idx
        ((continuous_const.mul (continuous_mvPoly_eval_eucl _)).mul
          ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul (continuous_mvPoly_eval_eucl _)).add
            (continuous_mvPoly_eval_eucl _)).add
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul (continuous_mvPoly_eval_eucl _)))))
      (integrableOn_cell_of_continuous M idx
        ((continuous_const.mul (continuous_mvPoly_eval_eucl _)).mul
          ((((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul (continuous_mvPoly_eval_eucl _)).add
            (continuous_mvPoly_eval_eucl _)).add
            ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul (continuous_mvPoly_eval_eucl _)))))
  have hflux : cylindricalFluxPairingF M u (f + g) V =
      cylindricalFluxPairingF M u f V + cylindricalFluxPairingF M u g V := by
    simp only [cylindricalFluxPairingF_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun side _ ↦ ?_
    rw [← mul_add]
    refine congrArg (RectMesh.faceSign side * ·) ?_
    have halt : ∀ x, altFluxF M u (f + g) idx k side x =
        altFluxF M u f idx k side x + altFluxF M u g idx k side x := fun x ↦ by
      simp only [altFluxF_def, BrokenQSpace.evalCell_add]
      split_ifs <;> ring
    have hpt : (fun y ↦ 2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 *
          altFluxF M u (f + g) idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
          (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) =
        fun y ↦ 2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 *
            altFluxF M u f idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
            (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) +
          2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 *
            altFluxF M u g idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
            (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y) := by
      ext y; rw [halt]; ring
    have hcont_s : Continuous (fun y : {j : Fin 2 // j ≠ k} → ℝ ↦
        2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1) := by
      refine continuous_const.mul ?_
      by_cases hk1 : (1 : Fin 2) = k
      · subst hk1; simp only [RectMesh.slicePoint_apply_self]; exact continuous_const
      · simp_rw [RectMesh.slicePoint_apply_ne k _ _ hk1]
        exact continuous_apply (⟨1, hk1⟩ : {j : Fin 2 // j ≠ k})
    rw [hpt]
    exact integral_add
      (integrableOn_faceDomain_of_continuous M idx k
        ((hcont_s.mul (continuous_slice_altFluxF_add M u f idx k side _)).mul
          ((continuous_mvPoly_eval_eucl _).comp (continuous_slicePoint_local k _))))
      (integrableOn_faceDomain_of_continuous M idx k
        ((hcont_s.mul (continuous_slice_altFluxF_add M u g idx k side _)).mul
          ((continuous_mvPoly_eval_eucl _).comp (continuous_slicePoint_local k _))))
  rw [hdiv, hflux]; ring

private theorem cylindricalDiscreteGradD_smul_eq (M : RectMesh 2)
    (hp₀ : 0 ≤ (M.grid 1).nodes 0) (deg : Fin 2 → ℕ) (u : EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (f : BrokenQSpace M deg) :
    cylindricalDiscreteGradD M hp₀ deg u (c • f) =
      c • cylindricalDiscreteGradD M hp₀ deg u f := by
  apply (cylindricalVecRieszEquiv M hp₀ deg).injective
  rw [map_smul]
  refine LinearMap.ext fun V ↦ ?_
  rw [LinearMap.smul_apply, smul_eq_mul]
  change cylindricalBrokenVecL2Inner M (cylindricalDiscreteGradD M hp₀ deg u (c • f)) V =
    c * cylindricalBrokenVecL2Inner M (cylindricalDiscreteGradD M hp₀ deg u f) V
  rw [cylindricalDiscreteGradD_spec, cylindricalDiscreteGradD_spec]
  have hdiv : cylindricalDivPairing M (c • f) V = c * cylindricalDivPairing M f V := by
    simp only [cylindricalDivPairing_eq, BrokenQSpace.evalCell_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hpt : (fun x ↦ 2 * Real.pi * (c * f.evalCell idx x) *
          (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
            x 1 * (V 1).gradCell idx 1 x)) =
        fun x ↦ c * (2 * Real.pi * f.evalCell idx x *
          (x 1 * (V 0).gradCell idx 0 x + (V 1).evalCell idx x +
            x 1 * (V 1).gradCell idx 1 x)) := funext fun _ ↦ by ring
    rw [hpt, integral_const_mul]
  have hflux : cylindricalFluxPairingF M u (c • f) V =
      c * cylindricalFluxPairingF M u f V := by
    simp only [cylindricalFluxPairingF_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun side _ ↦ ?_
    have halt : ∀ x, altFluxF M u (c • f) idx k side x =
        c * altFluxF M u f idx k side x := fun x ↦ by
      simp only [altFluxF_def, BrokenQSpace.evalCell_smul]
      split_ifs <;> ring
    have hpt : (fun y ↦ 2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 *
          altFluxF M u (c • f) idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
          (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) =
        fun y ↦ c * (2 * Real.pi * RectMesh.slicePoint k (M.faceCoord idx k side) y 1 *
          altFluxF M u f idx k side (RectMesh.slicePoint k (M.faceCoord idx k side) y) *
          (V k).evalCell idx (RectMesh.slicePoint k (M.faceCoord idx k side) y)) := by
      ext y; rw [halt]; ring
    rw [hpt, integral_const_mul]
    ring
  rw [hdiv, hflux]; ring

/-- `discreteDirOpL` is additive in `g_h`. -/
theorem discreteDirOpL_add (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h g₁ g₂ : ParticleTestSpace D)
    (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0))
    (pPar pPerp : ℝ) (y : PlasmonAxisymmCoord) :
    discreteDirOpL D u B kPar_h omega_h E_h (g₁ + g₂) idxP idxR pPar pPerp y =
      discreteDirOpL D u B kPar_h omega_h E_h g₁ idxP idxR pPar pPerp y +
        discreteDirOpL D u B kPar_h omega_h E_h g₂ idxP idxR pPar pPerp y := by
  have hslice_add : ParticleTestSpace.sliceAtR D (g₁ + g₂) idxR y.2.2.2 =
      ParticleTestSpace.sliceAtR D g₁ idxR y.2.2.2 +
        ParticleTestSpace.sliceAtR D g₂ idxR y.2.2.2 := by
    ext idxP'
    simp [ParticleTestSpace.sliceAtR, MvPolynomial.eval₂_add]
  have hgrad_add : discreteGradMomentumSlice D u (g₁ + g₂) idxR y.2.2.2 =
      discreteGradMomentumSlice D u g₁ idxR y.2.2.2 +
        discreteGradMomentumSlice D u g₂ idxR y.2.2.2 := by
    rw [discreteGradMomentumSlice, hslice_add]
    exact cylindricalDiscreteGradD_add_eq D.pMesh D.hpPerp_nonneg D.degP u _ _
  simp only [discreteDirOpL, discreteDPar, discreteDPerp, hgrad_add, Pi.add_apply,
    BrokenQSpace.evalCell_add]
  ring

/-- `discreteDirOpL` is homogeneous in `g_h`. -/
theorem discreteDirOpL_smul (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (c : ℝ) (g_h : ParticleTestSpace D)
    (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0))
    (pPar pPerp : ℝ) (y : PlasmonAxisymmCoord) :
    discreteDirOpL D u B kPar_h omega_h E_h (c • g_h) idxP idxR pPar pPerp y =
      c * discreteDirOpL D u B kPar_h omega_h E_h g_h idxP idxR pPar pPerp y := by
  have hslice_smul : ParticleTestSpace.sliceAtR D (c • g_h) idxR y.2.2.2 =
      c • ParticleTestSpace.sliceAtR D g_h idxR y.2.2.2 := by
    refine BrokenQSpace.ext (funext fun idxP' ↦ Subtype.ext ?_)
    dsimp only [ParticleTestSpace.sliceAtR, BrokenQSpace.smul_cellPoly, Pi.smul_apply,
      SetLike.val_smul]
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C]
  have hgrad_smul : discreteGradMomentumSlice D u (c • g_h) idxR y.2.2.2 =
      c • discreteGradMomentumSlice D u g_h idxR y.2.2.2 := by
    rw [discreteGradMomentumSlice, hslice_smul]
    exact cylindricalDiscreteGradD_smul_eq D.pMesh D.hpPerp_nonneg D.degP u c _
  simp only [discreteDirOpL, discreteDPar, discreteDPerp, hgrad_smul, Pi.smul_apply,
    BrokenQSpace.evalCell_smul]
  ring

/-- Full phase-space collision pairing
$\iiint_{pkx} N_h \mathcal{B}_\varepsilon (\eta_h \mathcal{L}_h E_h -
\omega_h \mathcal{L}_h \varphi_h) \mathcal{L}_h f_h$
summed over `(idxP, idxR)` cells and plasmon trajectory bundles. -/
noncomputable def semiDiscreteCollisionPairing (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (f_h φ_h : ParticleTestSpace D) (N_h η_h : PlasmonTestSpace D) : ℝ := by
  classical
  exact ∑ idxP : CellIdx D.pMesh, ∑ idxR : Fin (D.rMesh.N 0), ∑ q : Fin D.numBundles,
    ∫ x in D.pMesh.cell idxP,
      ∫ y in D.bundles q,
        if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
          2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
            (η_h q * discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y -
              omega_h.eval D y *
                discreteDirOpL D u B kPar_h omega_h E_h φ_h idxP idxR (x 0) (x 1) y) *
            discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
        else 0

theorem semiDiscreteCollisionPairing_def (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (f_h φ_h : ParticleTestSpace D) (N_h η_h : PlasmonTestSpace D) :
    semiDiscreteCollisionPairing D u B kPar_h omega_h E_h B_eps f_h φ_h N_h η_h =
      ∑ idxP : CellIdx D.pMesh, ∑ idxR : Fin (D.rMesh.N 0), ∑ q : Fin D.numBundles,
        ∫ x in D.pMesh.cell idxP,
          ∫ y in D.bundles q, by
            classical
            exact if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
              2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (η_h q * discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y -
                  omega_h.eval D y *
                    discreteDirOpL D u B kPar_h omega_h E_h φ_h idxP idxR (x 0) (x 1) y) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
            else 0 := rfl

/-- Solution predicate for the semi-discrete unconditionally conservative scheme. -/
def SolvesSemiDiscreteScheme (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (f_h dt_f_h : ParticleTestSpace D) (N_h dt_N_h : PlasmonTestSpace D) : Prop :=
  ∀ (φ_h : ParticleTestSpace D) (η_h : PlasmonTestSpace D),
    particleInner D φ_h dt_f_h + plasmonInner D η_h dt_N_h =
      semiDiscreteCollisionPairing D u B kPar_h omega_h E_h B_eps f_h φ_h N_h η_h

/-- Exact mass and energy conservation for the semi-discrete weak scheme:
for **every** solution `(f_h, N_h)` of `SolvesSemiDiscreteScheme`:
1. Mass conservation: `∂_t M_tot^h = (1, ∂_t f_h)_{px} + (0, ∂_t N_h)_{kx} = 0`;
2. Energy conservation: `∂_t E_tot^h = (E_h, ∂_t f_h)_{px} + (ω_h, ∂_t N_h)_{kx} = 0`. -/
theorem semiDiscrete_mass_and_energy_conservation (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {f_h dt_f_h : ParticleTestSpace D} {N_h dt_N_h : PlasmonTestSpace D}
    (hsol : SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps f_h dt_f_h N_h dt_N_h) :
    (particleInner D (BrokenQSpace.const D.prMesh D.prDeg 1) dt_f_h +
      plasmonInner D 0 dt_N_h = 0) ∧
    (particleInner D E_h dt_f_h + plasmonInner D omega_h dt_N_h = 0) := by
  classical
  refine ⟨?_, ?_⟩
  · have hm := hsol (BrokenQSpace.const D.prMesh D.prDeg 1) 0
    have hzero : semiDiscreteCollisionPairing D u B kPar_h omega_h E_h B_eps f_h
        (BrokenQSpace.const D.prMesh D.prDeg 1) N_h 0 = 0 := by
      simp only [semiDiscreteCollisionPairing]
      refine Finset.sum_eq_zero fun idxP _ ↦ Finset.sum_eq_zero fun idxR _ ↦
        Finset.sum_eq_zero fun q _ ↦ ?_
      have hpt : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ y : PlasmonAxisymmCoord,
          (if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
            2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              ((0 : PlasmonTestSpace D) q *
                discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y -
                omega_h.eval D y *
                  discreteDirOpL D u B kPar_h omega_h E_h
                    (BrokenQSpace.const D.prMesh D.prDeg 1) idxP idxR (x 0) (x 1) y) *
              discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
          else 0) = 0 := by
        intro x y
        split_ifs
        · rw [discreteDirOpL_const]; simp
        · rfl
      simp_rw [hpt, integral_zero]
    rw [hm, hzero]
  · have he := hsol E_h omega_h
    have hzero : semiDiscreteCollisionPairing D u B kPar_h omega_h E_h B_eps f_h
        E_h N_h omega_h = 0 := by
      simp only [semiDiscreteCollisionPairing]
      refine Finset.sum_eq_zero fun idxP _ ↦ Finset.sum_eq_zero fun idxR _ ↦
        Finset.sum_eq_zero fun q _ ↦ ?_
      have hpt : ∀ y ∈ D.bundles q, ∀ x : EuclideanSpace ℝ (Fin 2),
          (if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
            2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              (omega_h q * discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y -
                omega_h.eval D y *
                  discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y) *
              discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
          else 0) = 0 := by
        intro y hy x
        have hev : omega_h.eval D y = omega_h q := by
          simp only [PlasmonTestSpace.eval]
          rw [Finset.sum_eq_single q (fun s _ hne ↦ by
            rw [ite_eq_right (Set.disjoint_left.mp (D.hbundles_disj hne.symm) hy)])
            (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left hy]
        rw [hev]
        split_ifs <;> ring
      have hint_in : ∀ x : EuclideanSpace ℝ (Fin 2),
          (∫ y in D.bundles q,
            if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
              2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h q * discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y -
                  omega_h.eval D y *
                    discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
            else 0) = 0 := fun x ↦ by
        rw [setIntegral_congr_fun (D.hbundles_meas q) (fun y hy ↦ hpt y hy x), integral_zero]
      simp_rw [hint_in, integral_zero]
    rw [he, hzero]

/-- Exact algebraic cancellation identity for the axial momentum balance:
on every bundle `S_q` and radial cell `idxR`, the discrete integrand reduces to the boundary
residual factor `[1 - \partial_{\parallel, h} p_{z, h}]` plus any perpendicular discretization
residual `∂_{⊥, h} p_{z, h}`. -/
theorem semiDiscrete_momentum_identity (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h pz_h : ParticleTestSpace D)
    (kz_h : PlasmonTestSpace D) (hkz : ∀ q, kz_h q = kPar_h q)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {f_h dt_f_h : ParticleTestSpace D} {N_h dt_N_h : PlasmonTestSpace D}
    (hsol : SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps f_h dt_f_h N_h dt_N_h) :
    particleInner D pz_h dt_f_h + plasmonInner D kz_h dt_N_h =
      ∑ idxP : CellIdx D.pMesh, ∑ idxR : Fin (D.rMesh.N 0), ∑ q : Fin D.numBundles,
        ∫ x in D.pMesh.cell idxP,
          ∫ y in D.bundles q, by
            classical
            exact if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
              2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h.eval D y * kPar_h.eval D y *
                    discreteDPerp D u E_h idxP idxR (x 0) (x 1) y.2.2.2 *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    (1 - discreteDPar D u B pz_h idxP idxR (x 0) (x 1) y.2.2.2) -
                  omega_h.eval D y *
                    (omega_h.eval D y -
                      kPar_h.eval D y * discreteDPar D u B E_h idxP idxR (x 0) (x 1) y.2.2.2) *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    discreteDPerp D u pz_h idxP idxR (x 0) (x 1) y.2.2.2) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
            else 0 := by
  classical
  rw [hsol pz_h kz_h]
  simp only [semiDiscreteCollisionPairing]
  refine Finset.sum_congr rfl fun idxP _ ↦ Finset.sum_congr rfl fun idxR _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  refine setIntegral_congr_fun (D.pMesh.measurableSet_cell idxP) fun x _ ↦ ?_
  refine setIntegral_congr_fun (D.hbundles_meas q) fun y hy ↦ ?_
  have hev : ∀ f : PlasmonTestSpace D, f.eval D y = f q := fun f ↦ by
    simp only [PlasmonTestSpace.eval]
    rw [Finset.sum_eq_single q (fun s _ hne ↦ by
      rw [ite_eq_right (Set.disjoint_left.mp (D.hbundles_disj hne.symm) hy)])
      (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left hy]
  split_ifs
  · rw [hkz q, ← hev kPar_h]
    simp only [discreteDirOpL]
    ring
  · rfl

/-- Exact `Q^0` parallel gradient of cell-midpoint-projected `p_z`: on every interior `p_∥`-cell
`i < N₀ - 1` of uniform step `Δp_∥`, `∂_{∥, h} (Π_{p, h} p_∥) = 1`, while on the rightmost
boundary cell `i = N₀ - 1`, `∂_{∥, h} = 0`. -/
theorem q0_discreteDPar_pz_interior_and_boundary (M : RectMesh 2)
    {u : EuclideanSpace ℝ (Fin 2)} (hu₀ : 0 < u 0)
    (huniform : ∀ i₁ i₂ : Fin (M.N 0), (M.grid 0).width i₁ = (M.grid 0).width i₂)
    (i : Fin (M.N 0)) (j : Fin (M.N 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    let g : Fin (M.N 0) → Fin (M.N 1) → ℝ := fun a _ ↦ (M.grid 0).midpoint a
    let dPar := (discreteGradD M 0 u (piecewiseConst2D M g) 0).evalCell (cellIdx2D M i j) x
    (i.val + 1 < M.N 0 → dPar = 1) ∧
    (i.val + 1 = M.N 0 → dPar = 0) := by
  intro g dPar
  rw [show dPar = (q0BoundaryExt M g (i.val + 1) j.val - g i j) / (M.grid 0).width i from
    discreteGradD_q0_parallel M hu₀ g i j x]
  refine ⟨fun hi ↦ ?_, fun hb ↦ ?_⟩
  · rw [q0BoundaryExt_of_lt M g hi j.isLt]
    dsimp only [g]
    set i' : Fin (M.N 0) := ⟨i.val + 1, hi⟩
    have hmid_diff : (M.grid 0).midpoint i' - (M.grid 0).midpoint i = (M.grid 0).width i := by
      have hw : (M.grid 0).width i' = (M.grid 0).width i := huniform i' i
      simp only [Grid1D.midpoint_apply, Grid1D.width_apply, Grid1D.lower_apply,
        Grid1D.upper_apply] at hw ⊢
      have hsucc : (i.succ : Fin (M.N 0 + 1)) = i'.castSucc := Fin.ext rfl
      rw [hsucc] at hw ⊢
      linarith
    rw [hmid_diff, div_self ((M.grid 0).width_pos i).ne']
  · have heq : (⟨M.N 0 - 1, Nat.sub_lt (M.pos 0) (by decide)⟩ : Fin (M.N 0)) = i :=
      Fin.ext (by dsimp only; omega)
    rw [hb, q0BoundaryExt_right_boundary M g j, heq, sub_self, zero_div]

/-- Gaussian boundary estimate for the semi-discrete axial momentum residual:
under the Gaussian boundary decay hypothesis on the rightmost `p_∥` boundary strip (`i = N₀ - 1`),
the semi-discrete axial momentum residual satisfies `|∂_t P_{z, tot}^h| ≤ C_{tot} e^{-L^2}`. -/
theorem semiDiscrete_momentum_gaussian_boundary_bound (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h pz_h : ParticleTestSpace D)
    (kz_h : PlasmonTestSpace D) (hkz : ∀ q, kz_h q = kPar_h q)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {f_h dt_f_h : ParticleTestSpace D} {N_h dt_N_h : PlasmonTestSpace D}
    (hsol : SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps f_h dt_f_h N_h dt_N_h)
    (L C_bdry : ℝ)
    (hinterior_pz : ∀ idxP : CellIdx D.pMesh, ∀ idxR : Fin (D.rMesh.N 0),
      ∀ x ∈ D.pMesh.cell idxP, ∀ r ∈ (D.rMesh.grid 0).cell idxR,
        discreteDPerp D u pz_h idxP idxR (x 0) (x 1) r = 0 ∧
        ((idxP 0).val + 1 < D.pMesh.N 0 →
          discreteDPar D u B pz_h idxP idxR (x 0) (x 1) r = 1))
    (hbdry_L : ∀ idxP : CellIdx D.pMesh, ∀ idxR : Fin (D.rMesh.N 0),
      (idxP 0).val + 1 = D.pMesh.N 0 →
      ∀ q : Fin D.numBundles,
        |∫ x in D.pMesh.cell idxP, ∫ y in D.bundles q, by
          classical
          exact if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
            2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              (omega_h.eval D y * kPar_h.eval D y *
                discreteDPerp D u E_h idxP idxR (x 0) (x 1) y.2.2.2 *
                (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                (1 - discreteDPar D u B pz_h idxP idxR (x 0) (x 1) y.2.2.2)) *
              discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
          else 0| ≤ C_bdry * Real.exp (-L ^ 2)) :
    |particleInner D pz_h dt_f_h + plasmonInner D kz_h dt_N_h| ≤
      (D.pMesh.N 1 * D.rMesh.N 0 * D.numBundles : ℝ) * C_bdry * Real.exp (-L ^ 2) := by
  classical
  rw [semiDiscrete_momentum_identity D u B kPar_h omega_h E_h pz_h kz_h hkz B_eps hsol]
  have hterm_le : ∀ idxP : CellIdx D.pMesh, ∀ idxR : Fin (D.rMesh.N 0), ∀ q : Fin D.numBundles,
      |∫ x in D.pMesh.cell idxP, ∫ y in D.bundles q, by
        classical
        exact if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
          2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
            (omega_h.eval D y * kPar_h.eval D y *
                discreteDPerp D u E_h idxP idxR (x 0) (x 1) y.2.2.2 *
                (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                (1 - discreteDPar D u B pz_h idxP idxR (x 0) (x 1) y.2.2.2) -
              omega_h.eval D y *
                (omega_h.eval D y -
                  kPar_h.eval D y * discreteDPar D u B E_h idxP idxR (x 0) (x 1) y.2.2.2) *
                (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                discreteDPerp D u pz_h idxP idxR (x 0) (x 1) y.2.2.2) *
            discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
        else 0| ≤
      if (idxP 0).val + 1 = D.pMesh.N 0 then C_bdry * Real.exp (-L ^ 2) else 0 := by
    intro idxP idxR q
    by_cases hb : (idxP 0).val + 1 = D.pMesh.N 0
    · rw [ite_eq_left hb]
      have hcongr_x : (∫ x in D.pMesh.cell idxP, ∫ y in D.bundles q,
            if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
              2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h.eval D y * kPar_h.eval D y *
                    discreteDPerp D u E_h idxP idxR (x 0) (x 1) y.2.2.2 *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    (1 - discreteDPar D u B pz_h idxP idxR (x 0) (x 1) y.2.2.2) -
                  omega_h.eval D y *
                    (omega_h.eval D y -
                      kPar_h.eval D y * discreteDPar D u B E_h idxP idxR (x 0) (x 1) y.2.2.2) *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    discreteDPerp D u pz_h idxP idxR (x 0) (x 1) y.2.2.2) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
            else 0) =
          ∫ x in D.pMesh.cell idxP, ∫ y in D.bundles q,
            if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
              2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h.eval D y * kPar_h.eval D y *
                  discreteDPerp D u E_h idxP idxR (x 0) (x 1) y.2.2.2 *
                  (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                  (1 - discreteDPar D u B pz_h idxP idxR (x 0) (x 1) y.2.2.2)) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
            else 0 := by
        refine setIntegral_congr_fun (D.pMesh.measurableSet_cell idxP) fun x hx ↦ ?_
        refine setIntegral_congr_fun (D.hbundles_meas q) fun y _ ↦ ?_
        split_ifs with hy
        · rw [(hinterior_pz idxP idxR x hx y.2.2.2 hy).1]; ring
        · rfl
      simpa using hcongr_x ▸ hbdry_L idxP idxR hb q
    · rw [ite_eq_right hb]
      have hlt : (idxP 0).val + 1 < D.pMesh.N 0 := Nat.lt_of_le_of_ne (idxP 0).isLt hb
      have hzero_x : ∀ x ∈ D.pMesh.cell idxP,
          (∫ y in D.bundles q,
            if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
              2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h.eval D y * kPar_h.eval D y *
                    discreteDPerp D u E_h idxP idxR (x 0) (x 1) y.2.2.2 *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    (1 - discreteDPar D u B pz_h idxP idxR (x 0) (x 1) y.2.2.2) -
                  omega_h.eval D y *
                    (omega_h.eval D y -
                      kPar_h.eval D y * discreteDPar D u B E_h idxP idxR (x 0) (x 1) y.2.2.2) *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    discreteDPerp D u pz_h idxP idxR (x 0) (x 1) y.2.2.2) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
            else 0) = 0 := fun x hx ↦ by
        have hzero_y : ∀ y ∈ D.bundles q,
            (if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
              2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (omega_h.eval D y * kPar_h.eval D y *
                    discreteDPerp D u E_h idxP idxR (x 0) (x 1) y.2.2.2 *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    (1 - discreteDPar D u B pz_h idxP idxR (x 0) (x 1) y.2.2.2) -
                  omega_h.eval D y *
                    (omega_h.eval D y -
                      kPar_h.eval D y * discreteDPar D u B E_h idxP idxR (x 0) (x 1) y.2.2.2) *
                    (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) / x 1) *
                    discreteDPerp D u pz_h idxP idxR (x 0) (x 1) y.2.2.2) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
            else 0) = 0 := fun y _ ↦ by
          split_ifs with hy
          · have hpz := hinterior_pz idxP idxR x hx y.2.2.2 hy
            rw [hpz.1, hpz.2 hlt]; ring
          · rfl
        rw [setIntegral_congr_fun (D.hbundles_meas q) hzero_y, integral_zero]
      rw [setIntegral_congr_fun (D.pMesh.measurableSet_cell idxP) hzero_x, integral_zero, abs_zero]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun idxP _ ↦ Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun idxP _ ↦ Finset.sum_le_sum fun idxR _ ↦
    Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun idxP _ ↦ Finset.sum_le_sum fun idxR _ ↦
    Finset.sum_le_sum fun q _ ↦ hterm_le idxP idxR q) ?_
  have hsum_q : ∀ idxP : CellIdx D.pMesh, ∀ _idxR : Fin (D.rMesh.N 0),
      (∑ _q : Fin D.numBundles,
        if (idxP 0).val + 1 = D.pMesh.N 0 then C_bdry * Real.exp (-L ^ 2) else 0) =
      if (idxP 0).val + 1 = D.pMesh.N 0 then
        (D.numBundles : ℝ) * (C_bdry * Real.exp (-L ^ 2)) else 0 := fun idxP _ ↦ by
    split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_r : ∀ idxP : CellIdx D.pMesh,
      (∑ idxR : Fin (D.rMesh.N 0), ∑ q : Fin D.numBundles,
        if (idxP 0).val + 1 = D.pMesh.N 0 then C_bdry * Real.exp (-L ^ 2) else 0) =
      if (idxP 0).val + 1 = D.pMesh.N 0 then
        (D.rMesh.N 0 : ℝ) * ((D.numBundles : ℝ) * (C_bdry * Real.exp (-L ^ 2)))
      else 0 := fun idxP ↦ by
    rw [Finset.sum_congr rfl fun idxR _ ↦ hsum_q idxP idxR]
    split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_top :
      (∑ idxP : CellIdx D.pMesh, ∑ idxR : Fin (D.rMesh.N 0), ∑ q : Fin D.numBundles,
        if (idxP 0).val + 1 = D.pMesh.N 0 then C_bdry * Real.exp (-L ^ 2) else 0) =
      ∑ idxP : CellIdx D.pMesh,
        if (idxP 0).val + 1 = D.pMesh.N 0 then
          (D.rMesh.N 0 : ℝ) * ((D.numBundles : ℝ) * (C_bdry * Real.exp (-L ^ 2))) else 0 :=
    Finset.sum_congr rfl fun idxP _ ↦ hsum_r idxP
  rw [hsum_top]
  let e : CellIdx D.pMesh ≃ Fin (D.pMesh.N 0) × Fin (D.pMesh.N 1) :=
    { toFun := fun idx ↦ (idx 0, idx 1)
      invFun := fun p k ↦ match k with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun idx ↦ by ext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have he_sum : (∑ idxP : CellIdx D.pMesh,
        if (idxP 0).val + 1 = D.pMesh.N 0 then
          (D.rMesh.N 0 : ℝ) * ((D.numBundles : ℝ) * (C_bdry * Real.exp (-L ^ 2))) else 0) =
      ∑ p : Fin (D.pMesh.N 0) × Fin (D.pMesh.N 1),
        if p.1.val + 1 = D.pMesh.N 0 then
          (D.rMesh.N 0 : ℝ) * ((D.numBundles : ℝ) * (C_bdry * Real.exp (-L ^ 2))) else 0 :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [he_sum, Fintype.sum_prod_type]
  let i_last : Fin (D.pMesh.N 0) := ⟨D.pMesh.N 0 - 1, Nat.sub_lt (D.pMesh.pos 0) (by decide)⟩
  rw [Finset.sum_eq_single i_last]
  · have hlast : i_last.val + 1 = D.pMesh.N 0 := by
      change (D.pMesh.N 0 - 1) + 1 = D.pMesh.N 0
      have := D.pMesh.pos 0; omega
    simp only [ite_eq_left hlast, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring_nf
    exact le_rfl
  · intro a _ hne
    have hnot : ¬ (a.val + 1 = D.pMesh.N 0) := fun ha ↦ hne (Fin.ext (by
      change a.val = D.pMesh.N 0 - 1; omega))
    simp [ite_eq_right hnot]
  · intro h; exact False.elim (h (Finset.mem_univ _))

end Papers.arxiv_2505_20210
