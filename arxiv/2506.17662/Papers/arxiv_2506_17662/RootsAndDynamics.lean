module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolae Mihalache, Francois Vigneron,
   "Factorization of the quadratic Misiurewicz-Thurston polynomials", arXiv:2506.17662,
   https://arxiv.org/abs/2506.17662. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.FatouJulia
public import PaperLib.Dynamics.Complex.PolynomialFatouJulia
public import Papers.arxiv_2506_17662.Factorization

import PaperLib.Dynamics.Complex.BoettcherMandelbrot
import PaperLib.Dynamics.Complex.ParabolicMandelbrot
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Mandelbrot Set Dynamics, Root Classification, and Boundary Analysis

This module formalizes the dynamical properties, complete root-set classification,
boundary-membership refutation and sharp repair, and worked non-vacuity witnesses for quadratic
Misiurewicz–Thurston polynomials $q_{\ell, n}(z) = p_{\ell + n}(z) - p_\ell(z)$ from Nicolae
Mihalache and François Vigneron, *Factorization of the quadratic Misiurewicz-Thurston polynomials*
(`arXiv:2506.17662`):

- Orbit equations for $p_n(c) = f_c^{[n]}(0)$ (`eval_mandelbrotPoly`, `eq:defFundMap`), the
  bounded-orbit criteria for the Mandelbrot set $\mathcal{M}$
  (`mem_mandelbrotSet_iff_isBounded_eval_mandelbrotPoly`,
  `mem_mandelbrotSet_iff_forall_norm_eval_mandelbrotPoly_le_two`), complete invariance of the Fatou
  and Julia sets (`preimage_fatouSet_quadraticMap`, `image_fatouSet_quadraticMap`,
  `preimage_juliaSet_quadraticMap`, `image_juliaSet_quadraticMap`), the Julia-set
  connectivity characterization (`mem_mandelbrotSet_iff_isConnected_juliaSet`),
  postcritical finiteness of roots of $p_n$ and $q_{\ell, n}$
  (`isPostcriticallyFiniteQuadratic_of_eval_mandelbrotPoly_eq_zero`,
  `isPostcriticallyFiniteQuadratic_of_eval_misiurewiczPoly_eq_zero`), and inclusion of all
  hyperbolic centers in $\mathrm{int}(\mathcal{M}) \subseteq \mathcal{M}$
  (`mem_interior_mandelbrotSet_of_eval_mandelbrotPoly_eq_zero`,
  `hyperbolicCenters_subset_interior_mandelbrotSet`,
  `hyperbolicCenters_disjoint_frontier_mandelbrotSet`,
  `hyperbolicCenters_subset_mandelbrotSet`, `MisFactor.tex:125-140, 156-160`).
- Complete root-set classification of $q_{\ell, n}$ (`eval_misiurewiczPoly_eq_zero_iff_mem`,
  `roots_toFinset_misiurewiczPoly`, `MisFactor.tex:281-282`) and inclusion of all
  Misiurewicz–Thurston parameters $\mathrm{Mis}(\ell, n) \subseteq \mathcal{M}$
  (`misiurewiczPoints_subset_mandelbrotSet`).
- **Boundary-membership note (`MisFactor.tex:221-222`)**: refutation of the remark that all roots
  of $q_{\ell, n}$ ($\ell \ge 2$, $n \ge 1$) lie in $\partial \mathcal{M}$—since
  $0 \in \mathrm{Hyp}(1)$ (and $-1 \in \mathrm{Hyp}(2)$ for even $n$) is a root in the interior
  $\mathrm{int}(\mathcal{M})$ (`exists_root_misiurewiczPoly_notMem_frontier_mandelbrotSet`,
  `not_forall_root_misiurewiczPoly_mem_frontier_mandelbrotSet`)—together with the sharp
  dynamical and algebraic characterization
  (`root_misiurewiczPoly_mem_hyperbolicCenters_or_misiurewiczPoints`).
- Worked witnesses for $(\ell, n) = (2, 1)$ ($\mathrm{Mis}(2, 1) = \{-2\}$,
  $m_{2, 1}(z) = z + 2$, $q_{2, 1}(z) = z^3 (z + 2)$) and cardinality counts for
  $(\ell, n) = (2, 2)$ and $(2, 4)$ (`card_misiurewiczPoints_two_two`,
  `card_misiurewiczPoints_two_four`).
-/

public section

open Filter Polynomial
open scoped Polynomial Topology

namespace Papers.arxiv_2506_17662

/-! ### Mandelbrot set and critical orbit equations (`MisFactor.tex:125-140, 156-160`) -/

/-- Critical orbit evaluation identity (`eq:defFundMap`): for all $n \in \mathbb{N}$ and
$c \in \mathbb{C}$, $p_n(c) = f_c^{[n]}(0)$. -/
theorem eval_mandelbrotPoly (n : ℕ) (c : ℂ) :
    (Complex.mandelbrotPoly n).eval c = (Complex.quadraticMap c)^[n] 0 :=
  Complex.eval_mandelbrotPoly n c

/-- Bounded-orbit characterization of the Mandelbrot set (`MisFactor.tex:126-127`):
$c \in \mathcal{M}$ iff the sequence $(p_n(c))_{n \in \mathbb{N}}$ is bounded in $\mathbb{C}$. -/
theorem mem_mandelbrotSet_iff_isBounded_eval_mandelbrotPoly (c : ℂ) :
    c ∈ Complex.mandelbrotSet ↔
      Bornology.IsBounded (Set.range fun n : ℕ => (Complex.mandelbrotPoly n).eval c) := by
  simp only [eval_mandelbrotPoly, Complex.mem_mandelbrotSet_iff, Polynomial.filledJuliaSet_def,
    Set.mem_ofPred_eq, Complex.eval_quadraticPoly_eq_quadraticMap]

/-- Escape-radius criterion for the Mandelbrot set (`MisFactor.tex:129-132`): $c \in \mathcal{M}$
iff $\lvert p_n(c) \rvert \le 2$ for every $n \in \mathbb{N}$. -/
theorem mem_mandelbrotSet_iff_forall_norm_eval_mandelbrotPoly_le_two (c : ℂ) :
    c ∈ Complex.mandelbrotSet ↔ ∀ n : ℕ, ‖(Complex.mandelbrotPoly n).eval c‖ ≤ 2 := by
  simp only [eval_mandelbrotPoly]
  exact Complex.mem_mandelbrotSet_iff_forall_norm_iterate_le_two

private lemma nonconstant_quadraticMap (c : ℂ) :
    ∃ z₁ z₂ : ℂ, Complex.quadraticMap c z₁ ≠ Complex.quadraticMap c z₂ := by
  refine ⟨0, 1, ?_⟩
  simp only [Complex.quadraticMap_def]
  intro h
  have h1 : (1 : ℂ) = 0 := by linear_combination -h
  exact one_ne_zero h1

private lemma surjective_quadraticMap (c : ℂ) : Function.Surjective (Complex.quadraticMap c) := by
  intro w
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C (c - w) : ℂ[X]).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_add_C (by decide : 0 < 2) (c - w)]
    decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C (c - w)) hdeg
  refine ⟨z, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hz
  rw [Complex.quadraticMap_def]
  linear_combination hz

/-- Complete invariance of the Fatou set $\mathcal{F}_c$ under $f_c$ (`MisFactor.tex:139`):
$f_c^{-1}(\mathcal{F}_c) = \mathcal{F}_c$. -/
theorem preimage_fatouSet_quadraticMap (c : ℂ) :
    (Complex.quadraticMap c) ⁻¹' Dynamics.fatouSet (Complex.quadraticMap c) =
      Dynamics.fatouSet (Complex.quadraticMap c) :=
  Dynamics.preimage_fatouSet_eq (Complex.differentiable_quadraticMap c)
    (nonconstant_quadraticMap c)

/-- Forward invariance of the Fatou set $\mathcal{F}_c$ under $f_c$ (`MisFactor.tex:139`):
$f_c(\mathcal{F}_c) = \mathcal{F}_c$. -/
theorem image_fatouSet_quadraticMap (c : ℂ) :
    (Complex.quadraticMap c) '' Dynamics.fatouSet (Complex.quadraticMap c) =
      Dynamics.fatouSet (Complex.quadraticMap c) := by
  conv_lhs => rw [← preimage_fatouSet_quadraticMap c]
  exact (surjective_quadraticMap c).image_preimage _

/-- Complete invariance of the Julia set $\mathcal{J}_c$ under $f_c$ (`MisFactor.tex:139`):
$f_c^{-1}(\mathcal{J}_c) = \mathcal{J}_c$. -/
theorem preimage_juliaSet_quadraticMap (c : ℂ) :
    (Complex.quadraticMap c) ⁻¹' Dynamics.juliaSet (Complex.quadraticMap c) =
      Dynamics.juliaSet (Complex.quadraticMap c) :=
  Dynamics.preimage_juliaSet_eq (Complex.differentiable_quadraticMap c)
    (nonconstant_quadraticMap c)

/-- Forward invariance of the Julia set $\mathcal{J}_c$ under $f_c$ (`MisFactor.tex:139`):
$f_c(\mathcal{J}_c) = \mathcal{J}_c$. -/
theorem image_juliaSet_quadraticMap (c : ℂ) :
    (Complex.quadraticMap c) '' Dynamics.juliaSet (Complex.quadraticMap c) =
      Dynamics.juliaSet (Complex.quadraticMap c) := by
  conv_lhs => rw [← preimage_juliaSet_quadraticMap c]
  exact (surjective_quadraticMap c).image_preimage _

/-- Fundamental connectedness dichotomy (`MisFactor.tex:140`): for $c \in \mathbb{C}$,
$c \in \mathcal{M}$ if and only if the Julia set $\mathcal{J}_c$ is connected. -/
theorem mem_mandelbrotSet_iff_isConnected_juliaSet (c : ℂ) :
    c ∈ Complex.mandelbrotSet ↔ IsConnected (Dynamics.juliaSet (Complex.quadraticMap c)) := by
  have hdeg : 2 ≤ (Complex.quadraticPoly c).natDegree := by
    rw [Complex.natDegree_quadraticPoly]
  rw [← Complex.isConnected_filledJuliaSet_quadraticPoly_iff_mem_mandelbrotSet,
    Polynomial.isConnected_filledJuliaSet_iff hdeg,
    ← Polynomial.isConnected_juliaSet_iff hdeg,
    Complex.eval_quadraticPoly_eq_quadraticMap]

private lemma iterate_quadraticMap_mul_zero_eq_zero {c : ℂ} {n : ℕ}
    (hc : (Complex.quadraticMap c)^[n] 0 = 0) (q : ℕ) :
    (Complex.quadraticMap c)^[n * q] 0 = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hc, ih]

/-- Every root of $p_n$ ($n \ge 1$) has a periodic critical orbit and is therefore postcritically
finite (`MisFactor.tex:156-157`). -/
theorem isPostcriticallyFiniteQuadratic_of_eval_mandelbrotPoly_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {c : ℂ} (hc : (Complex.mandelbrotPoly n).eval c = 0) :
    c.IsPostcriticallyFiniteQuadratic := by
  rw [Complex.isPostcriticallyFiniteQuadratic_iff]
  have hc0 : (Complex.quadraticMap c)^[n] 0 = 0 :=
    (eval_mandelbrotPoly_eq_zero_iff n c).mp hc
  refine Set.Finite.subset
    ((Finset.range n).image (fun r => (Complex.quadraticMap c)^[r] 0)).finite_toSet ?_
  rintro _ ⟨m, rfl⟩
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨m % n, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt m hn)), ?_⟩
  dsimp only
  conv_rhs => rw [← Nat.div_add_mod m n, add_comm, Function.iterate_add_apply,
    iterate_quadraticMap_mul_zero_eq_zero hc0]

/-- Every root of $p_n$ ($n \ge 1$) has finite critical orbit and therefore belongs to the
Mandelbrot set $\mathcal{M}$ (`MisFactor.tex:156`). -/
theorem mem_mandelbrotSet_of_eval_mandelbrotPoly_eq_zero {n : ℕ} (hn : 1 ≤ n) {c : ℂ}
    (hc : (Complex.mandelbrotPoly n).eval c = 0) : c ∈ Complex.mandelbrotSet :=
  (isPostcriticallyFiniteQuadratic_of_eval_mandelbrotPoly_eq_zero hn hc).mem_mandelbrotSet

private lemma contDiff_iterate_quadraticMap_prod (n : ℕ) :
    ContDiff ℂ 1 (fun p : ℂ × ℂ => (Complex.quadraticMap p.1)^[n] p.2) := by
  induction n with
  | zero =>
    exact contDiff_snd
  | succ n ih =>
    have heq : (fun p : ℂ × ℂ => (Complex.quadraticMap p.1)^[n + 1] p.2) =
        fun p : ℂ × ℂ => ((Complex.quadraticMap p.1)^[n] p.2) ^ 2 + p.1 := by
      ext p
      rw [Function.iterate_succ_apply', Complex.quadraticMap_def]
    rw [heq]
    exact (ih.pow 2).add contDiff_fst

private lemma deriv_iterate_quadraticMap_zero {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    deriv ((Complex.quadraticMap c)^[n]) 0 = 0 := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  rw [add_comm, Function.iterate_succ]
  have hcomp : HasDerivAt ((Complex.quadraticMap c)^[m] ∘ Complex.quadraticMap c)
      (deriv ((Complex.quadraticMap c)^[m]) (Complex.quadraticMap c 0) * (2 * 0)) 0 :=
    HasDerivAt.comp (0 : ℂ)
      (((Complex.differentiable_quadraticMap c).iterate m).differentiableAt.hasDerivAt)
      (Complex.hasDerivAt_quadraticMap c 0)
  rw [hcomp.deriv, mul_zero, mul_zero]

/-- Douady–Hubbard openness around hyperbolic centers (`MisFactor.tex:160`): every root $c_0$ of
$p_n$ ($n \ge 1$) lies in the topological interior $\mathrm{int}(\mathcal{M})$, since the
superattracting $n$-cycle $z = 0$ perturbs analytically to an attracting $n$-cycle on a neighborhood
of $c_0$. -/
theorem mem_interior_mandelbrotSet_of_eval_mandelbrotPoly_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {c₀ : ℂ} (hc : (Complex.mandelbrotPoly n).eval c₀ = 0) :
    c₀ ∈ interior Complex.mandelbrotSet := by
  let f : ℂ × ℂ → ℂ := fun p => (Complex.quadraticMap p.1)^[n] p.2 - p.2
  have hf_cd : ContDiff ℂ 1 f :=
    (contDiff_iterate_quadraticMap_prod n).sub contDiff_snd
  have dfu : HasStrictFDerivAt f (fderiv ℂ f (c₀, 0)) (c₀, 0) :=
    hf_cd.hasStrictFDerivAt one_ne_zero
  let L : ℂ →L[ℂ] ℂ := fderiv ℂ f (c₀, 0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ
  have hL_fderiv : HasFDerivAt (fun z : ℂ => f (c₀, z)) L 0 :=
    dfu.hasFDerivAt.comp (0 : ℂ) (hasFDerivAt_prodMk_right c₀ (0 : ℂ))
  have hslice_deriv : HasDerivAt (fun z : ℂ => f (c₀, z)) (-1) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => (Complex.quadraticMap c₀)^[n] z) 0 0 := by
      have hd : HasDerivAt ((Complex.quadraticMap c₀)^[n])
          (deriv ((Complex.quadraticMap c₀)^[n]) 0) 0 :=
        (((Complex.differentiable_quadraticMap c₀).iterate n).differentiableAt
          (x := (0 : ℂ))).hasDerivAt
      rwa [deriv_iterate_quadraticMap_zero hn c₀] at hd
    have hsub := h1.sub (hasDerivAt_id (0 : ℂ))
    rw [zero_sub] at hsub
    exact hsub
  have hL1 : L 1 = -1 := by
    have hL_eq : L = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-1 : ℂ) :=
      hL_fderiv.unique hslice_deriv.hasFDerivAt
    simp [hL_eq]
  have if₂u : L.IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse (g := -ContinuousLinearMap.id ℂ ℂ)
      (by ext; simp [hL1]) (by ext; simp [hL1])
  let ψ : ℂ → ℂ := dfu.implicitFunctionOfProdDomain if₂u
  have hfu0 : f (c₀, 0) = 0 := by
    simp only [f, ← eval_mandelbrotPoly n c₀, hc, sub_zero]
  have hev_per : ∀ᶠ c in 𝓝 c₀, Function.IsPeriodicPt (Complex.quadraticMap c) n (ψ c) := by
    filter_upwards [dfu.eventually_apply_implicitFunctionOfProdDomain if₂u] with c hfc
    rw [hfu0, sub_eq_zero] at hfc
    exact hfc
  have hψ_cont : ContinuousAt ψ c₀ :=
    (dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u).continuousAt
  have hψ_zero : ψ c₀ = 0 := by
    have hlim : Tendsto ψ (𝓝 c₀) (𝓝 0) := dfu.tendsto_implicitFunctionOfProdDomain if₂u
    exact tendsto_nhds_unique hψ_cont.tendsto hlim
  let multFn : ℂ → ℂ := fun c =>
    ∏ k ∈ Finset.range n, (2 * (Complex.quadraticMap c)^[k] (ψ c))
  have hmult_eq : ∀ c : ℂ, deriv ((Complex.quadraticMap c)^[n]) (ψ c) = multFn c := by
    intro c
    rw [Dynamics.deriv_iterate_eq_prod fun k _ => Complex.differentiable_quadraticMap c _]
    simp only [multFn, Complex.deriv_quadraticMap]
  have hmult_cont : ContinuousAt multFn c₀ := by
    have hF_cont : ∀ m : ℕ, Continuous
        (fun p : ℂ × ℂ => ∏ k ∈ Finset.range m, (2 * (Complex.quadraticMap p.1)^[k] p.2)) := by
      intro m
      induction m with
      | zero => simp [continuous_const]
      | succ m ih =>
        simp only [Finset.prod_range_succ]
        exact ih.mul (continuous_const.mul (contDiff_iterate_quadraticMap_prod m).continuous)
    exact (hF_cont n).continuousAt.comp (continuousAt_id.prodMk hψ_cont)
  have hmult_zero : multFn c₀ = 0 := by
    rw [← hmult_eq c₀, hψ_zero, deriv_iterate_quadraticMap_zero hn c₀]
  have hev_lt : ∀ᶠ c in 𝓝 c₀, ‖deriv ((Complex.quadraticMap c)^[n]) (ψ c)‖ < 1 := by
    have hnorm_cont : ContinuousAt (fun c => ‖multFn c‖) c₀ := hmult_cont.norm
    have hlt0 : ‖multFn c₀‖ < 1 := by simp [hmult_zero]
    filter_upwards [hnorm_cont.eventually (gt_mem_nhds hlt0)] with c hc_lt
    simpa only [hmult_eq c] using hc_lt
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hev_per, hev_lt] with c hper hlt
  have hattr : Dynamics.IsAttractingPeriodicPt (Complex.quadraticMap c) n (ψ c) := by
    rw [Dynamics.isAttractingPeriodicPt_iff, Dynamics.isAttractingFixedPt_iff]
    exact ⟨Nat.pos_of_ne_zero (by omega), hper,
      ((Complex.differentiable_quadraticMap c).iterate n).differentiableAt, hlt⟩
  exact Complex.mem_mandelbrotSet_of_isAttractingPeriodicPt hattr

/-- Every hyperbolic center of order $n \in \mathbb{N}$ lies in the topological interior
$\mathrm{int}(\mathcal{M})$ (`MisFactor.tex:160`). -/
theorem hyperbolicCenters_subset_interior_mandelbrotSet (n : ℕ) :
    (hyperbolicCenters n : Set ℂ) ⊆ interior Complex.mandelbrotSet := by
  intro c hc
  obtain ⟨hn, hev, _⟩ := mem_hyperbolicCenters_iff.mp hc
  exact mem_interior_mandelbrotSet_of_eval_mandelbrotPoly_eq_zero hn hev

/-- Every hyperbolic center of order $n \in \mathbb{N}$ is disjoint from the topological
boundary $\partial \mathcal{M}$ (`MisFactor.tex:160`). -/
theorem hyperbolicCenters_disjoint_frontier_mandelbrotSet (n : ℕ) :
    Disjoint (hyperbolicCenters n : Set ℂ) (frontier Complex.mandelbrotSet) := by
  rw [Set.disjoint_left]
  intro c hc hfr
  exact hfr.2 (hyperbolicCenters_subset_interior_mandelbrotSet n hc)

/-- Every hyperbolic center of order $n \in \mathbb{N}$ lies in the Mandelbrot set $\mathcal{M}$
(`MisFactor.tex:156`). -/
theorem hyperbolicCenters_subset_mandelbrotSet (n : ℕ) :
    (hyperbolicCenters n : Set ℂ) ⊆ Complex.mandelbrotSet :=
  (hyperbolicCenters_subset_interior_mandelbrotSet n).trans interior_subset

/-! ### Complete root-set classification of `q_{ℓ, n}` (`MisFactor.tex:281-282`) -/

/-- Complete root classification for $q_{\ell, n}$ (`MisFactor.tex:281-282`): for all
$\ell \in \mathbb{N}$ and $n \ge 1$, a point $z \in \mathbb{C}$ satisfies $q_{\ell, n}(z) = 0$ iff
either $z \in \mathrm{Hyp}(k)$ for some $k \mid n$, or $z \in \mathrm{Mis}(j, k)$ for some
$k \mid n$ and $2 \le j \le \ell$. -/
theorem eval_misiurewiczPoly_eq_zero_iff_mem (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (misiurewiczPoly ℓ n).eval z = 0 ↔
      (∃ k ∈ n.divisors, z ∈ hyperbolicCenters k) ∨
        (∃ k ∈ n.divisors, ∃ j ∈ Finset.Icc 2 ℓ, z ∈ misiurewiczPoints j k) := by
  rw [misiurewiczPoly_eq_prod ℓ hn, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod, mul_eq_zero,
    pow_eq_zero_iff', eval_gleasonPoly_eq_zero_iff, Finset.prod_eq_zero_iff,
    eval_misiurewiczReducedPoly_eq_zero_iff]
  constructor
  · rintro ⟨k, hk, hhyp | hmis⟩
    · exact Or.inl ⟨k, hk, hhyp.1⟩
    · exact Or.inr ⟨k, hk, hmis⟩
  · rintro (⟨k, hk, hhyp⟩ | ⟨k, hk, j, hj, hmis⟩)
    · have hk1 : 1 ≤ k := Nat.pos_of_mem_divisors hk
      have hη : hyperbolicMultiplicity ℓ k ≠ 0 := by
        rcases ℓ with _ | ℓ
        · simp [hyperbolicMultiplicity_zero_left hk1]
        · rw [hyperbolicMultiplicity_of_one_le (by omega) hk1]
          exact Nat.succ_ne_zero _
      exact ⟨k, hk, Or.inl ⟨hhyp, hη⟩⟩
    · exact ⟨k, hk, Or.inr ⟨j, hj, hmis⟩⟩

/-- Finite-set decomposition of the root set of $q_{\ell, n}$ for all $\ell \in \mathbb{N}$ and
$n \ge 1$ (`MisFactor.tex:281-282`). -/
theorem roots_toFinset_misiurewiczPoly (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (misiurewiczPoly ℓ n).roots.toFinset =
      (n.divisors.biUnion hyperbolicCenters) ∪
        (n.divisors.biUnion fun k => (Finset.Icc 2 ℓ).biUnion fun j => misiurewiczPoints j k) := by
  ext z
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (misiurewiczPoly_ne_zero ℓ hn),
    Polynomial.IsRoot, eval_misiurewiczPoly_eq_zero_iff_mem ℓ hn z]
  simp only [Finset.mem_union, Finset.mem_biUnion]

private lemma iterate_quadraticMap_add_mul_eq {c : ℂ} {ℓ n : ℕ}
    (hc : (Complex.quadraticMap c)^[ℓ + n] 0 = (Complex.quadraticMap c)^[ℓ] 0) (q : ℕ) :
    (Complex.quadraticMap c)^[ℓ + n * q] 0 = (Complex.quadraticMap c)^[ℓ] 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hrew : ℓ + n * (q + 1) = n + (ℓ + n * q) := by ring
    rw [hrew, Function.iterate_add_apply, ih, ← Function.iterate_add_apply, add_comm, hc]

/-- Every root of $q_{\ell, n}$ ($n \ge 1$) has a pre-periodic critical orbit and is therefore
postcritically finite. -/
theorem isPostcriticallyFiniteQuadratic_of_eval_misiurewiczPoly_eq_zero (ℓ : ℕ) {n : ℕ}
    (hn : 1 ≤ n) {c : ℂ} (hc : (misiurewiczPoly ℓ n).eval c = 0) :
    c.IsPostcriticallyFiniteQuadratic := by
  rw [Complex.isPostcriticallyFiniteQuadratic_iff]
  have hper : (Complex.quadraticMap c)^[ℓ + n] 0 = (Complex.quadraticMap c)^[ℓ] 0 :=
    (eval_misiurewiczPoly_eq_zero_iff ℓ n c).mp hc
  refine Set.Finite.subset
    ((Finset.range (ℓ + n)).image (fun r => (Complex.quadraticMap c)^[r] 0)).finite_toSet ?_
  rintro _ ⟨m, rfl⟩
  rw [Finset.coe_image, Set.mem_image]
  by_cases hlt : m < ℓ
  · exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  · set d : ℕ := m - ℓ
    refine ⟨ℓ + d % n, Finset.mem_coe.mpr (Finset.mem_range.mpr (by
      have := Nat.mod_lt d hn; omega)), ?_⟩
    dsimp only
    have hm_eq : m = ℓ + (n * (d / n) + d % n) := by
      rw [Nat.div_add_mod d n]
      dsimp [d]
      omega
    have h1 : (Complex.quadraticMap c)^[ℓ + d % n] 0 =
        (Complex.quadraticMap c)^[d % n] ((Complex.quadraticMap c)^[ℓ] 0) := by
      rw [add_comm, Function.iterate_add_apply]
    have h2 : (Complex.quadraticMap c)^[m] 0 =
        (Complex.quadraticMap c)^[d % n] ((Complex.quadraticMap c)^[ℓ + n * (d / n)] 0) := by
      conv_lhs => rw [hm_eq, show ℓ + (n * (d / n) + d % n) = d % n + (ℓ + n * (d / n)) by ring,
        Function.iterate_add_apply]
    rw [h1, h2, iterate_quadraticMap_add_mul_eq hper]

/-- Every root of $q_{\ell, n}$ ($n \ge 1$) has finite critical orbit and therefore lies in the
Mandelbrot set $\mathcal{M}$. -/
theorem mem_mandelbrotSet_of_eval_misiurewiczPoly_eq_zero (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) {c : ℂ}
    (hc : (misiurewiczPoly ℓ n).eval c = 0) : c ∈ Complex.mandelbrotSet :=
  (isPostcriticallyFiniteQuadratic_of_eval_misiurewiczPoly_eq_zero ℓ hn hc).mem_mandelbrotSet

/-- Every Misiurewicz–Thurston parameter $c \in \mathrm{Mis}(\ell, n)$ lies in the Mandelbrot
set $\mathcal{M}$. -/
theorem misiurewiczPoints_subset_mandelbrotSet (ℓ n : ℕ) :
    (misiurewiczPoints ℓ n : Set ℂ) ⊆ Complex.mandelbrotSet := by
  intro c hc
  by_cases hn0 : n = 0
  · subst hn0
    simp at hc
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rcases ℓ with _ | ℓ
    · rw [misiurewiczPoints_zero_left] at hc
      exact hyperbolicCenters_subset_mandelbrotSet n hc
    · obtain ⟨_, hev, _, _⟩ := (mem_misiurewiczPoints_iff (Nat.succ_pos ℓ)).mp hc
      exact mem_mandelbrotSet_of_eval_misiurewiczPoly_eq_zero (ℓ + 1) hn1 hev

/-! ### Boundary-membership counterexamples and sharp repair (`MisFactor.tex:221-222`) -/

/-- For every $n \in \mathbb{N}$, $p_n(0) = 0$. -/
theorem eval_zero_mandelbrotPoly (n : ℕ) : (Complex.mandelbrotPoly n).eval 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Complex.mandelbrotPoly_succ, ih]

/-- For all $\ell, n \in \mathbb{N}$, $q_{\ell, n}(0) = 0$. -/
theorem eval_zero_misiurewiczPoly (ℓ n : ℕ) : (misiurewiczPoly ℓ n).eval 0 = 0 := by
  rw [misiurewiczPoly_def, Polynomial.eval_sub, eval_zero_mandelbrotPoly,
    eval_zero_mandelbrotPoly, sub_self]

/-- $0 \in \mathrm{int}(\mathcal{M})$ does not belong to the topological boundary
$\partial \mathcal{M}$. -/
theorem zero_notMem_frontier_mandelbrotSet : (0 : ℂ) ∉ frontier Complex.mandelbrotSet :=
  fun h => h.2 Complex.zero_mem_interior_mandelbrotSet

/-- **Counterexample (`MisFactor.tex:221-222`)**: for every $\ell \ge 2$ and $n \ge 1$,
$q_{\ell, n}$ admits a root ($c = 0 \in \mathrm{Hyp}(1)$) outside $\partial \mathcal{M}$. -/
theorem exists_root_misiurewiczPoly_notMem_frontier_mandelbrotSet {ℓ n : ℕ} (hℓ : 2 ≤ ℓ)
    (hn : 1 ≤ n) :
    ∃ c : ℂ, (misiurewiczPoly ℓ n).eval c = 0 ∧ c ∉ frontier Complex.mandelbrotSet := by
  have hmult : (misiurewiczPoly ℓ n).rootMultiplicity 0 = ℓ + 1 := by
    rw [rootMultiplicity_zero_misiurewiczPoly ℓ hn, hyperbolicMultiplicity_one_right]
  have hge3 : 3 ≤ (misiurewiczPoly ℓ n).rootMultiplicity 0 := by omega
  have h0_root : (misiurewiczPoly ℓ n).eval 0 = 0 :=
    (Polynomial.rootMultiplicity_pos (misiurewiczPoly_ne_zero ℓ hn)).mp
      (lt_of_lt_of_le (by decide) hge3)
  exact ⟨0, h0_root, zero_notMem_frontier_mandelbrotSet⟩

/-- **Refutation of `MisFactor.tex:221-222`**: it is false that for all $\ell \ge 2$ and $n \ge 1$,
every root of $q_{\ell, n}$ lies in $\partial \mathcal{M}$. -/
theorem not_forall_root_misiurewiczPoly_mem_frontier_mandelbrotSet :
    ¬ (∀ ℓ n : ℕ, 2 ≤ ℓ → 1 ≤ n →
      ∀ c : ℂ, (misiurewiczPoly ℓ n).eval c = 0 → c ∈ frontier Complex.mandelbrotSet) := by
  intro h
  exact zero_notMem_frontier_mandelbrotSet
    (h 2 1 le_rfl le_rfl 0 (eval_zero_misiurewiczPoly 2 1))

/-- For even $n$ (illustrated at $\ell = 2, n = 2$), $c = -1 \in \mathrm{Hyp}(2)$ is also a root
of $q_{2, 2}$. -/
theorem neg_one_eval_misiurewiczPoly_two_two : (misiurewiczPoly 2 2).eval (-1) = 0 := by
  refine (eval_misiurewiczPoly_eq_zero_iff_mem 2 (by decide : 1 ≤ 2) (-1)).mpr ?_
  refine Or.inl ⟨2, by decide, ?_⟩
  simp [hyperbolicCenters_two]

/-- $-1 \in \mathrm{int}(\mathcal{M})$ (the period-$2$ bulb) does not belong to
$\partial \mathcal{M}$. -/
theorem neg_one_notMem_frontier_mandelbrotSet : (-1 : ℂ) ∉ frontier Complex.mandelbrotSet :=
  fun h => h.2 Complex.neg_one_mem_interior_mandelbrotSet

/-- **Sharp repair of `MisFactor.tex:221-222`**: for all $\ell \in \mathbb{N}$ and $n \ge 1$,
every root $c$ of $q_{\ell, n}$ lies in $\mathcal{M}$ (rather than $\partial \mathcal{M}$), makes
$f_c^{[\ell]}(0)$ periodic of period dividing $n$, and belongs either to a hyperbolic center
$\mathrm{Hyp}(k)$ ($k \mid n$) or to a Misiurewicz–Thurston set $\mathrm{Mis}(j, k)$
($k \mid n$, $2 \le j \le \ell$). -/
theorem root_misiurewiczPoly_mem_hyperbolicCenters_or_misiurewiczPoints (ℓ : ℕ) {n : ℕ}
    (hn : 1 ≤ n) {c : ℂ} (hc : (misiurewiczPoly ℓ n).eval c = 0) :
    c ∈ Complex.mandelbrotSet ∧
      Function.IsPeriodicPt (Complex.quadraticMap c) n ((Complex.quadraticMap c)^[ℓ] 0) ∧
      ((∃ k ∈ n.divisors, c ∈ hyperbolicCenters k) ∨
        (∃ k ∈ n.divisors, ∃ j ∈ Finset.Icc 2 ℓ, c ∈ misiurewiczPoints j k)) := by
  refine ⟨mem_mandelbrotSet_of_eval_misiurewiczPoly_eq_zero ℓ hn hc, ?_,
    (eval_misiurewiczPoly_eq_zero_iff_mem ℓ hn c).mp hc⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm]
  exact (eval_misiurewiczPoly_eq_zero_iff ℓ n c).mp hc

/-! ### Non-vacuity and worked witnesses at `(\ell, n) = (2, 1)`, `(2, 2)`, `(2, 4)` -/

/-- The band-merging tip $c = -2$ belongs to $\mathrm{Mis}(2, 1)$. -/
theorem neg_two_mem_misiurewiczPoints_two_one : (-2 : ℂ) ∈ misiurewiczPoints 2 1 := by
  rw [mem_misiurewiczPoints_iff (by decide : 1 ≤ 2)]
  have hdiv1 : (1 : ℕ).properDivisors = ∅ := by decide
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · rw [misiurewiczPoly_def, show 2 + 1 = 3 by rfl, Complex.mandelbrotPoly_succ 2,
      Complex.mandelbrotPoly_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    norm_num
  · simp [misiurewiczPoly_one_left]
  · simp [hdiv1]

/-- Non-vacuity witness: $\mathrm{Mis}(2, 1)$ is nonempty. -/
theorem nonempty_misiurewiczPoints_two_one : (misiurewiczPoints 2 1).Nonempty :=
  ⟨-2, neg_two_mem_misiurewiczPoints_two_one⟩

/-- Exact computation: $\mathrm{Mis}(2, 1) = \{-2\}$. -/
theorem misiurewiczPoints_two_one : misiurewiczPoints 2 1 = {-2} := by
  have hcard : (misiurewiczPoints 2 1).card = 1 := by
    rw [card_misiurewiczPoints 2 (by decide : 1 ≤ 1), misiurewiczCountFactor_def,
      hyperbolicCenters_one]
    decide
  rw [Finset.card_eq_one] at hcard
  obtain ⟨a, ha⟩ := hcard
  have hmem := neg_two_mem_misiurewiczPoints_two_one
  rw [ha, Finset.mem_singleton] at hmem
  rw [ha, hmem]

/-- Explicit reduced polynomial: $m_{2, 1}(z) = z + 2$. -/
theorem misiurewiczReducedPoly_two_one : misiurewiczReducedPoly 2 1 = Polynomial.X + 2 := by
  rw [misiurewiczReducedPoly_def, misiurewiczPoints_two_one, Finset.prod_singleton,
    map_neg, sub_neg_eq_add, map_ofNat]

/-- Explicit Misiurewicz–Thurston polynomial: $q_{2, 1}(z) = z^3 (z + 2)$. -/
theorem misiurewiczPoly_two_one :
    misiurewiczPoly 2 1 = Polynomial.X ^ 3 * (Polynomial.X + 2) := by
  rw [misiurewiczPoly_def, show 2 + 1 = 3 by rfl, Complex.mandelbrotPoly_succ 2,
    Complex.mandelbrotPoly_two]
  ring

/-- Root multiplicity at $0 \in \mathrm{Hyp}(1)$: $(q_{2, 1}).\mathrm{rootMultiplicity}(0) = 3$. -/
theorem rootMultiplicity_misiurewiczPoly_two_one_zero :
    (misiurewiczPoly 2 1).rootMultiplicity 0 = 3 := by
  rw [rootMultiplicity_zero_misiurewiczPoly 2 (by decide : 1 ≤ 1),
    hyperbolicMultiplicity_one_right]

/-- Root multiplicity at $-2 \in \mathrm{Mis}(2, 1)$:
$(q_{2, 1}).\mathrm{rootMultiplicity}(-2) = 1$. -/
theorem rootMultiplicity_misiurewiczPoly_two_one_neg_two :
    (misiurewiczPoly 2 1).rootMultiplicity (-2) = 1 :=
  rootMultiplicity_misiurewiczPoly_of_mem_misiurewiczPoints le_rfl le_rfl le_rfl dvd_rfl
    neg_two_mem_misiurewiczPoints_two_one

/-- Worked example cardinality count: $\lvert \mathrm{Mis}(2, 2) \rvert = 2$. -/
theorem card_misiurewiczPoints_two_two : (misiurewiczPoints 2 2).card = 2 := by
  rw [card_misiurewiczPoints 2 (by decide : 1 ≤ 2), misiurewiczCountFactor_def,
    hyperbolicCenters_two]
  decide

/-- Worked example cardinality count: $\lvert \mathrm{Mis}(2, 4) \rvert = 12$. -/
theorem card_misiurewiczPoints_two_four : (misiurewiczPoints 2 4).card = 12 := by
  rw [card_misiurewiczPoints 2 (by decide : 1 ≤ 4), misiurewiczCountFactor_def,
    card_hyperbolicCenters_four]
  decide

end Papers.arxiv_2506_17662
