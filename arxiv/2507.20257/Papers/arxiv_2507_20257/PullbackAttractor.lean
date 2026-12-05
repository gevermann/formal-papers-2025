module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Silvia Sastre-Gómez,
   "Non-autonomous problem for a $2m$-th order semilinear nonlocal parabolic equation",
   arXiv:2507.20257v1, https://arxiv.org/abs/2507.20257, DOI:
   https://doi.org/10.1007/s00028-025-01174-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_20257/README.md.
-/

public import Papers.arxiv_2507_20257.Comparison

/-!
# Pullback Attractor in $X_1^+$ and Existence of Positive Non-Autonomous Equilibria

Pullback dynamics on the order interval
$X_1^+ = \{u \in H_0^m(\Omega) : \phi_1^+ \le u \le \phi_0^+\}$ and existence of positive
non-autonomous equilibria for the $2m$-th order semilinear nonlocal parabolic problem on
$\Omega \subset \mathbb{R}^N$:

1. Ordering of autonomous equilibria $\phi_1^+ \le \phi_0^+$ from semigroup comparison and
   asymptotic convergence $T_0(t)\phi_1^+ \to \phi_0^+$ (`equilibrium_le_of_tendsto_semigroup`).
2. Positive forward invariance $S(t, s)(X_1^+) \subseteq X_1^+$ ($s \le t$) of the closed order
   interval $X_1^+$, proved both from abstract two-sided semigroup comparison
   (`mapsTo_wkp0OrderInterval_of_comparison`) and directly from mild-solution comparison on
   $[-R, R]$ (`mapsTo_wkp0OrderInterval_of_mildComparison`) as well as globally Lipschitz
   comparison (`mapsTo_wkp0OrderInterval_of_globalLipschitz_mildComparison`).
3. Existence and uniqueness of the compact bounded-universe pullback attractor $A_{X_1^+}$ for the
   restricted evolution process $S|_{X_1^+}$ with ambient fiber inclusion
   $\iota(A_{X_1^+}(t)) \subseteq A(t) \cap X_1^+$
   (`existsUnique_pullbackAttractor_restrict_X1Plus`).
4. Verification that every complete trajectory confined to $A_{X_1^+}$ is a positive
   non-autonomous equilibrium with past-bounded singleton fibers
   (`isNonautonomousEquilibrium_of_mem_pullbackAttractor_X1Plus`) and existence of a past-bounded
   positive non-autonomous equilibrium $\xi$ in the positive cone $\mathcal{C}$ with
   $\xi(r) \in A(r) \cap X_1^+$ for all $r \in \mathbb{R}$
   (`exists_nonautonomousEquilibrium_mem_cone`,
   `exists_nonautonomousEquilibrium_of_comparison`).

## Main declarations

- `Papers.arxiv_2507_20257.equilibrium_le_of_tendsto_semigroup`: equilibrium ordering
  $\phi_1^+ \le \phi_0^+$ from semigroup comparison and convergence as $t \to +\infty$.
- `Papers.arxiv_2507_20257.mapsTo_wkp0OrderInterval_of_comparison`,
  `Papers.arxiv_2507_20257.mapsTo_wkp0OrderInterval_of_mildComparison`,
  `Papers.arxiv_2507_20257.mapsTo_wkp0OrderInterval_of_globalLipschitz_mildComparison`:
  forward invariance of $X_1^+ = \{u \in H_0^m(\Omega) : \phi_1^+ \le u \le \phi_0^+\}$.
- `Papers.arxiv_2507_20257.existsUnique_pullbackAttractor_restrict_X1Plus`: unique compact
  pullback attractor of $S$ restricted to $X_1^+$.
- `Papers.arxiv_2507_20257.isNonautonomousEquilibrium_of_mem_pullbackAttractor_X1Plus`,
  `Papers.arxiv_2507_20257.exists_nonautonomousEquilibrium_mem_cone`,
  `Papers.arxiv_2507_20257.exists_nonautonomousEquilibrium_of_comparison`: existence of a
  positive non-autonomous equilibrium in $H_0^m(\Omega)$.

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 2.2 (pp. 8–9, lines 412–425): `equilibrium_le_of_tendsto_semigroup`.
- Section 2.2 (p. 9, lines 427–436): `mapsTo_wkp0OrderInterval_of_comparison`,
  `mapsTo_wkp0OrderInterval_of_mildComparison`,
  `mapsTo_wkp0OrderInterval_of_globalLipschitz_mildComparison`.
- Section 2.2, Definition 2.6 and Theorem 2.7 (p. 9, lines 440–447):
  `existsUnique_pullbackAttractor_restrict_X1Plus`,
  `isNonautonomousEquilibrium_of_mem_pullbackAttractor_X1Plus`,
  `exists_nonautonomousEquilibrium_mem_cone`,
  `exists_nonautonomousEquilibrium_of_comparison`.

## Formalization Notes

Statement discrepancies documented in `README.md#formalization-notes`:
- Section 2.2, line 434: the swapped display $\phi_1^+ \le T_0(t - s) u_0 \le S(t, s) u_0 \le
  T_1(t - s) u_0 \le \phi_0^+$ is repaired to $\phi_1^+ = T_1(t - s)\phi_1^+ \le S(t, s) u_0 \le
  T_0(t - s)\phi_0^+ = \phi_0^+$ matching Theorem 2.5.
- Section 2.2, Theorem 2.7 (lines 440–447): Theorem 2.7 invokes the existence of an ambient
  compact pullback attractor $A$ of $S$ in $H_0^m(\Omega)$ at line 446 without proving it in the
  active text, so $A$ is supplied explicitly as a hypothesis.
-/

public section

namespace Papers.arxiv_2507_20257

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Equilibrium ordering and forward invariance of the order interval $X_1^+$ -/

section ForwardInvariance

/-- Ordering of autonomous equilibria from semigroup comparison and asymptotic convergence:
if $\phi_1$ is a fixed point of $T_1(t)$ for $t \ge 0$, $T_1(t)\phi_1 \le T_0(t)\phi_1$ for all
$t \ge 0$, and $T_0(t)\phi_1 \to \phi_0$ in $H_0^m(\Omega)$ as $t \to +\infty$, then
$\phi_1 \le \phi_0$. -/
theorem equilibrium_le_of_tendsto_semigroup
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T₁ T₀ : ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    {φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 m}
    (hT₁_eq : ∀ t : ℝ, 0 ≤ t → T₁ t φ₁ = φ₁)
    (hcomp : ∀ t : ℝ, 0 ≤ t → T₁ t φ₁ ≤ T₀ t φ₁)
    (htend : Filter.Tendsto (fun t : ℝ ↦ T₀ t φ₁) Filter.atTop (𝓝 φ₀)) :
    φ₁ ≤ φ₀ := by
  have hclosed : IsClosed {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u} := by
    have heq : {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u} =
        (fun u ↦ u - φ₁) ⁻¹' {w : TauCeti.Wkp0 volume Ω 2 m | 0 ≤ w} := by
      ext u; simp [sub_nonneg]
    rw [heq]
    exact (TauCeti.Wkp0.isClosed_nonneg m).preimage (continuous_id.sub continuous_const)
  refine hclosed.mem_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact (hT₁_eq t ht).symm.trans_le (hcomp t ht)

/-- Forward invariance of the order interval
$X_1^+ = \{u \in H_0^m(\Omega) : \phi_1 \le u \le \phi_0\}$ under an evolution family $S(t, s)$:
if $\phi_1, \phi_0 \in H_0^m(\Omega)$ are fixed points of $T_1(\tau)$ and $T_0(\tau)$ for all
$\tau \ge 0$ and $T_1(t - s) u_0 \le S(t, s) u_1 \le T_0(t - s) u_2$ whenever $s \le t$ and
$u_0 \le u_1 \le u_2$, then $S(t, s)$ maps $X_1^+$ into $X_1^+$ for all $s \le t$. -/
theorem mapsTo_wkp0OrderInterval_of_comparison
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T₁ T₀ : ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    {S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    {φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 m}
    (hT₁ : ∀ τ : ℝ, 0 ≤ τ → T₁ τ φ₁ = φ₁)
    (hT₀ : ∀ τ : ℝ, 0 ≤ τ → T₀ τ φ₀ = φ₀)
    (hcomp : ∀ ⦃s t : ℝ⦄, s ≤ t → ∀ ⦃u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m⦄,
      u₀ ≤ u₁ → u₁ ≤ u₂ → T₁ (t - s) u₀ ≤ S t s u₁ ∧ S t s u₁ ≤ T₀ (t - s) u₂) :
    ∀ ⦃s t : ℝ⦄, s ≤ t →
      MapsTo (S t s) {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}
        {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀} := by
  intro s t hst u hu
  have hτ : 0 ≤ t - s := sub_nonneg.mpr hst
  have h := hcomp hst hu.1 hu.2
  exact ⟨(hT₁ (t - s) hτ).symm.trans_le h.1, h.2.trans_eq (hT₀ (t - s) hτ)⟩

/-- Forward invariance of $X_1^+ = \{u \in H_0^m(\Omega) : \phi_1 \le u \le \phi_0\}$ directly
from mild-solution comparison on $[-R, R]$: if $0 \le \phi_1 \le \phi_0$ with
$\phi_0(x) \le R$ a.e. on a bounded domain $\Omega$, $\phi_1$ and $\phi_0$ are stationary mild
solutions of the lower and upper auxiliary equations, and trajectories $r \mapsto S(r, s)u$ from
$u \in X_1^+$ solve the time-rescaled nonlocal problem with $|S(r, s)u(x)| \le R$ a.e. on
$[s, t]$, then $S(t, s)(X_1^+) \subseteq X_1^+$ for all $s \le t$. -/
theorem mapsTo_wkp0OrderInterval_of_mildComparison
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS_lin : S_lin.IsPositive)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ R : ℝ} {a : ℝ → ℝ → ℝ} {φInv : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ → ℝ}
    {fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hfL2 : ∀ (r : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        fL2 r u x = f x r (wkp0ValueL2 N m Ω u x))
    {gAux1 gAux0 : ℝ → ℝ}
    {gAux1L2 gAux0L2 : TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hgAux1 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux1L2 u x = gAux1 (wkp0ValueL2 N m Ω u x))
    (hgAux0 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux0L2 u x = gAux0 (wkp0ValueL2 N m Ω u x))
    {φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 m}
    (hφ₁_nn : 0 ≤ φ₁) (hφ₁₀ : φ₁ ≤ φ₀)
    (hφ₀_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      wkp0ValueL2 N m Ω φ₀ x ≤ R)
    (hφ₁_sol : ∀ τ : ℝ, 0 ≤ τ → IsAuxMildSolution N m Ω S_lin gAux1L2 τ (fun _ ↦ φ₁))
    (hφ₀_sol : ∀ τ : ℝ, 0 ≤ τ → IsAuxMildSolution N m Ω S_lin gAux0L2 τ (fun _ ↦ φ₀))
    {S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    (hS_sol : ∀ ⦃s t : ℝ⦄, s ≤ t →
      ∀ u ∈ {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀},
        IsRescaledNonlocalMildSolution N m Ω S_lin pA lam₀ a φInv fL2 s (t - s) (fun r ↦ S r s u) ∧
          S s s u = u)
    (hS_bdd : ∀ ⦃s t : ℝ⦄, s ≤ t →
      ∀ u ∈ {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀},
        ∀ r ∈ Set.Icc s t,
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
            |wkp0ValueL2 N m Ω (S r s u) x| ≤ R)
    {γ L : ℝ} (hL : 0 ≤ L) {h_lo h_hi : ℝ → ℝ}
    (hh_lo_mono : MonotoneOn h_lo (Set.Icc (-R) R))
    (hh_hi_mono : MonotoneOn h_hi (Set.Icc (-R) R))
    (hh_lo_lip : ∀ y₁ ∈ Set.Icc (-R) R, ∀ y₂ ∈ Set.Icc (-R) R,
      |h_lo y₁ - h_lo y₂| ≤ L * |y₁ - y₂|)
    (hh_hi_lip : ∀ y₁ ∈ Set.Icc (-R) R, ∀ y₂ ∈ Set.Icc (-R) R,
      |h_hi y₁ - h_hi y₂| ≤ L * |y₁ - y₂|)
    (hsandwich_lo : ∀ (t : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m),
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y ∈ Set.Icc (-R) R,
        γ * y + gAux1 y ≤ h_lo y ∧
          h_lo y ≤ γ * y + (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ * f x (φInv t) y)
    (hsandwich_hi : ∀ (t : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m),
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y ∈ Set.Icc (-R) R,
        γ * y + (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ * f x (φInv t) y ≤ h_hi y ∧
          h_hi y ≤ γ * y + gAux0 y) :
    ∀ ⦃s t : ℝ⦄, s ≤ t →
      MapsTo (S t s) {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}
        {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀} := by
  have hφ₁_ae : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      wkp0ValueL2 N m Ω φ₁ :=
    (Lp.coeFn_nonneg _).mpr (wkp0ValueL2_nonneg_iff.mp hφ₁_nn)
  have hφ₁₀_ae : wkp0ValueL2 N m Ω φ₁ ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      wkp0ValueL2 N m Ω φ₀ :=
    (Lp.coeFn_le _ _).mpr (wkp0ValueL2_le_iff.mp hφ₁₀)
  have hφ₁_abs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |wkp0ValueL2 N m Ω φ₁ x| ≤ R := by
    filter_upwards [hφ₁_ae, hφ₁₀_ae, hφ₀_bdd] with x hx1 hx10 hx0
    rw [abs_of_nonneg hx1]
    exact hx10.trans hx0
  have hφ₀_abs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |wkp0ValueL2 N m Ω φ₀ x| ≤ R := by
    filter_upwards [hφ₁_ae, hφ₁₀_ae, hφ₀_bdd] with x hx1 hx10 hx0
    rw [abs_of_nonneg (hx1.trans hx10)]
    exact hx0
  intro s t hst u hu
  have hτ : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsol := hS_sol hst u hu
  have hcmp := firstTheo_of_linfty_bound hΩ hS_lin hfL2 hgAux1 hgAux0 hu.1 hu.2
    (hφ₁_sol (t - s) hτ) rfl hsol.1 hsol.2 (hφ₀_sol (t - s) hτ) rfl
    (fun _ _ ↦ hφ₁_abs)
    (fun ξ hξ ↦ hS_bdd hst u hu (s + ξ) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    (fun _ _ ↦ hφ₀_abs)
    hL hh_lo_mono hh_hi_mono hh_lo_lip hh_hi_lip
    (fun r _ ↦ hsandwich_lo r) (fun r _ ↦ hsandwich_hi r)
  exact hcmp t ⟨hst, by linarith⟩

/-- Forward invariance of $X_1^+ = \{u \in H_0^m(\Omega) : \phi_1 \le u \le \phi_0\}$ under
globally Lipschitz auxiliary reactions on $\mathbb{R}$ (requiring no $L^\infty$ bound on
trajectories or equilibria, valid for all $N > 2m$). -/
theorem mapsTo_wkp0OrderInterval_of_globalLipschitz_mildComparison
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS_lin : S_lin.IsPositive)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ K : ℝ} {a : ℝ → ℝ → ℝ} {φInv : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ → ℝ}
    {fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hfL2 : ∀ (r : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        fL2 r u x = f x r (wkp0ValueL2 N m Ω u x))
    {gAux1 gAux0 : ℝ → ℝ}
    {gAux1L2 gAux0L2 : TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hgAux1 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux1L2 u x = gAux1 (wkp0ValueL2 N m Ω u x))
    (hgAux0 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux0L2 u x = gAux0 (wkp0ValueL2 N m Ω u x))
    (hK : 0 ≤ K)
    (hgAux1_lip : ∀ y₁ y₂ : ℝ, |gAux1 y₁ - gAux1 y₂| ≤ K * |y₁ - y₂|)
    (hgAux0_lip : ∀ y₁ y₂ : ℝ, |gAux0 y₁ - gAux0 y₂| ≤ K * |y₁ - y₂|)
    (hsandwich : ∀ (t : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m),
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y : ℝ,
        gAux1 y ≤ (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ * f x (φInv t) y ∧
          (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ * f x (φInv t) y ≤ gAux0 y)
    {φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 m}
    (hφ₁_sol : ∀ τ : ℝ, 0 ≤ τ → IsAuxMildSolution N m Ω S_lin gAux1L2 τ (fun _ ↦ φ₁))
    (hφ₀_sol : ∀ τ : ℝ, 0 ≤ τ → IsAuxMildSolution N m Ω S_lin gAux0L2 τ (fun _ ↦ φ₀))
    {S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    (hS_sol : ∀ ⦃s t : ℝ⦄, s ≤ t →
      ∀ u ∈ {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀},
        IsRescaledNonlocalMildSolution N m Ω S_lin pA lam₀ a φInv fL2 s (t - s) (fun r ↦ S r s u) ∧
          S s s u = u) :
    ∀ ⦃s t : ℝ⦄, s ≤ t →
      MapsTo (S t s) {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}
        {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀} := by
  intro s t hst u hu
  have hτ : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsol := hS_sol hst u hu
  exact firstTheo_of_global_lipschitz_aux hΩ hS_lin hfL2 hgAux1 hgAux0 hK hgAux1_lip hgAux0_lip
    (fun r _ ↦ hsandwich r) hu.1 hu.2 (hφ₁_sol (t - s) hτ) rfl hsol.1 hsol.2
    (hφ₀_sol (t - s) hτ) rfl t ⟨hst, by linarith⟩

end ForwardInvariance

/-! ### Restricted pullback attractor on $X_1^+$ and positive non-autonomous equilibria -/

section PullbackAttractorX1Plus

variable {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}

/-- Existence and uniqueness of the compact bounded-universe pullback attractor on the closed
forward-invariant order interval $X_1^+ = \{u \in H_0^m(\Omega) : \phi_1 \le u \le \phi_0\}$:
if $S$ is an evolution process on $H_0^m(\Omega)$ admitting a compact bounded-universe pullback
attractor $A$ and leaving $X_1^+$ forward-invariant, then `Dynamics.Semigroup.restrictProcess`
admits a unique compact bounded-universe pullback attractor $A_{X_1^+}$ on $X_1^+$, and its ambient
fibers satisfy $\iota(A_{X_1^+}(t)) \subseteq A(t) \cap X_1^+$ for all $t \in \mathbb{R}$. -/
theorem existsUnique_pullbackAttractor_restrict_X1Plus
    {S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    (hS : Dynamics.Semigroup.IsEvolutionProcess S)
    {A : ℝ → Set (TauCeti.Wkp0 volume Ω 2 m)}
    (hA : Dynamics.Semigroup.IsCompactPullbackAttractor S A)
    {φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 m}
    (hX1_inv : ∀ ⦃s t : ℝ⦄, s ≤ t →
      MapsTo (S t s) {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}
        {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}) :
    ∃! A_X1 : ℝ → Set {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀},
      Dynamics.Semigroup.IsCompactPullbackAttractor
        (Dynamics.Semigroup.restrictProcess S hX1_inv) A_X1 ∧
      ∀ t : ℝ,
        Subtype.val '' A_X1 t ⊆
          A t ∩ {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀} := by
  rcases hA.existsUnique_restrictProcess_of_isClosed hS (isClosed_wkp0OrderInterval φ₁ φ₀)
      hX1_inv with ⟨A_X1, hA_X1, huniq⟩
  exact ⟨A_X1,
    ⟨hA_X1, hA.image_val_restrictProcess_subset_inter hS hX1_inv hA_X1⟩,
    fun A' ⟨hA', _⟩ ↦ huniq A' hA'⟩

private lemma isNonautonomousEquilibrium_of_completeTrajectory_ge
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    {φ₁ : TauCeti.Wkp0 volume Ω 2 m}
    (hφ₁_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 < wkp0ValueL2 N m Ω φ₁ x)
    {ξ : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hξ_traj : Dynamics.Semigroup.IsCompleteProcessTrajectory S ξ)
    (hξ_ge : ∀ t : ℝ, φ₁ ≤ ξ t) :
    IsNonautonomousEquilibrium N m Ω S ξ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hφ₁_lt : 0 < φ₁ := wkp0_pos_of_ae_pos hΩ_ne hφ₁_pos
  have hφ₁_nn : 0 ≤ φ₁ := hφ₁_lt.le
  have hφ₁_ne : φ₁ ≠ 0 := hφ₁_lt.ne'
  have hξ_ae_ne : ∀ r : ℝ, ∀ᵐ x ∂μ, wkp0ValueL2 N m Ω (ξ r) x ≠ 0 := fun r ↦ by
    have hle : wkp0ValueL2 N m Ω φ₁ ≤ᵐ[μ] wkp0ValueL2 N m Ω (ξ r) :=
      (Lp.coeFn_le _ _).mpr (wkp0ValueL2_le_iff.mp (hξ_ge r))
    filter_upwards [hφ₁_pos, hle] with x hx hle_x
    exact (hx.trans_le hle_x).ne'
  have hδ_pos : 0 < ‖wkp0ValueL2 N m Ω φ₁‖ :=
    norm_pos_iff.mpr fun h0 ↦
      hφ₁_ne (wkp0ValueL2_injective N m Ω (h0.trans (map_zero _).symm))
  have hδ_le : ∀ t : ℝ, ‖wkp0ValueL2 N m Ω φ₁‖ ≤ ‖ξ t‖ := fun t ↦
    (norm_wkp0ValueL2_le_of_nonneg_of_le hφ₁_nn (hξ_ge t)).trans (norm_wkp0ValueL2_le (ξ t))
  rw [isNonautonomousEquilibrium_iff]
  refine ⟨hξ_traj, fun t ↦ hφ₁_lt.trans_le (hξ_ge t), fun s t ↦ ?_,
    ⟨‖wkp0ValueL2 N m Ω φ₁‖, hδ_pos,
      Filter.Eventually.of_forall hδ_le, Filter.Eventually.of_forall hδ_le⟩⟩
  filter_upwards [hξ_ae_ne s, hξ_ae_ne t] with x hxs hxt
  exact ⟨fun hs ↦ (hxs hs).elim, fun ht ↦ (hxt ht).elim⟩

/-- Every complete trajectory of `restrictProcess S hX1_inv` lying in a compact pullback attractor
$A_{X_1^+}$ on $X_1^+ = \{u \in H_0^m(\Omega) : \phi_1 \le u \le \phi_0\}$ on a nonempty open
set $\Omega \subset \mathbb{R}^N$, where $\phi_1 > 0$ a.e. on $\Omega$, defines a positive
non-autonomous equilibrium of $S$ in $H_0^m(\Omega)$ with past-bounded singleton fibers. -/
theorem isNonautonomousEquilibrium_of_mem_pullbackAttractor_X1Plus
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    {φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 m}
    (hφ₁_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 < wkp0ValueL2 N m Ω φ₁ x)
    (hX1_inv : ∀ ⦃s t : ℝ⦄, s ≤ t →
      MapsTo (S t s) {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}
        {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀})
    {A_X1 : ℝ → Set {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}}
    (hA_X1 : Dynamics.Semigroup.IsCompactPullbackAttractor
      (Dynamics.Semigroup.restrictProcess S hX1_inv) A_X1)
    {γ : ℝ → {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}}
    (hγ : Dynamics.Semigroup.IsCompleteProcessTrajectory
      (Dynamics.Semigroup.restrictProcess S hX1_inv) γ)
    (hγ_mem : ∀ r : ℝ, γ r ∈ A_X1 r) :
    IsNonautonomousEquilibrium N m Ω S (fun r ↦ (γ r : TauCeti.Wkp0 volume Ω 2 m)) ∧
      Dynamics.Semigroup.IsPastBoundedFamily
        (fun r ↦ {(γ r : TauCeti.Wkp0 volume Ω 2 m)}) := by
  have hγ_bdd : Dynamics.Semigroup.IsPastBoundedFamily (fun r ↦ {γ r}) :=
    hA_X1.isPastBoundedFamily.mono fun r ↦ Set.singleton_subset_iff.mpr (hγ_mem r)
  refine ⟨isNonautonomousEquilibrium_of_completeTrajectory_ge hΩ_ne hφ₁_pos
    ((Dynamics.Semigroup.isCompleteProcessTrajectory_restrictProcess_iff hX1_inv).mp hγ)
    (fun t ↦ (γ t).2.1), ?_⟩
  simpa only [Set.image_singleton] using
    Dynamics.Semigroup.isPastBoundedFamily_image_val_iff.mpr hγ_bdd

/-- Existence of a past-bounded positive non-autonomous equilibrium in the positive cone
$\mathcal{C}$: on a nonempty open set $\Omega \subset \mathbb{R}^N$, if $S$ is an evolution
process on $H_0^m(\Omega)$ admitting a compact bounded-universe pullback attractor $A$ and leaving
$X_1^+ = \{u \in H_0^m(\Omega) : \phi_1 \le u \le \phi_0\}$ forward-invariant with
$\phi_1 \le \phi_0$ and $\phi_1 > 0$ a.e. on $\Omega$, then there exists a past-bounded positive
non-autonomous equilibrium $\xi : \mathbb{R} \to H_0^m(\Omega)$ of $S$ satisfying
$\xi(r) \in A(r) \cap X_1^+$ for all $r \in \mathbb{R}$. -/
theorem exists_nonautonomousEquilibrium_mem_cone
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    (hS : Dynamics.Semigroup.IsEvolutionProcess S)
    {A : ℝ → Set (TauCeti.Wkp0 volume Ω 2 m)}
    (hA : Dynamics.Semigroup.IsCompactPullbackAttractor S A)
    {φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 m}
    (hφ : φ₁ ≤ φ₀)
    (hφ₁_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 < wkp0ValueL2 N m Ω φ₁ x)
    (hX1_inv : ∀ ⦃s t : ℝ⦄, s ≤ t →
      MapsTo (S t s) {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}
        {u : TauCeti.Wkp0 volume Ω 2 m | φ₁ ≤ u ∧ u ≤ φ₀}) :
    ∃ ξ : ℝ → TauCeti.Wkp0 volume Ω 2 m,
      (∀ r : ℝ, ξ r ∈ A r ∧ φ₁ ≤ ξ r ∧ ξ r ≤ φ₀) ∧
      Dynamics.Semigroup.IsPastBoundedFamily (fun r ↦ {ξ r}) ∧
      IsNonautonomousEquilibrium N m Ω S ξ := by
  rcases existsUnique_pullbackAttractor_restrict_X1Plus hS hA hX1_inv with
    ⟨A_X1, ⟨hA_X1, hA_sub⟩, _⟩
  rcases hA_X1.nonempty_restrictProcess_of_nonempty hX1_inv (nonempty_wkp0OrderInterval hφ) 0 with
    ⟨y₀, hy₀⟩
  rcases (Dynamics.Semigroup.isProcessStrictlyInvariant_iff_forall_exists_trajectory
      (hS.restrictProcess hX1_inv).map_self
      (fun _ _ _ hsτ hτt y ↦ (hS.restrictProcess hX1_inv).map_trans hsτ hτt y)).mp
      hA_X1.isProcessStrictlyInvariant 0 y₀ hy₀ with ⟨γ, hγ, _, hγ_mem⟩
  have hγ_eq := isNonautonomousEquilibrium_of_mem_pullbackAttractor_X1Plus
    hΩ_ne hφ₁_pos hX1_inv hA_X1 hγ hγ_mem
  refine ⟨fun r ↦ (γ r : TauCeti.Wkp0 volume Ω 2 m), fun r ↦ ?_, hγ_eq.2, hγ_eq.1⟩
  have hr := hA_sub r ⟨γ r, hγ_mem r, rfl⟩
  exact ⟨hr.1, hr.2.1, hr.2.2⟩

/-- End-to-end existence of a past-bounded positive non-autonomous equilibrium from two-sided
autonomous semigroup comparison: on a nonempty open set $\Omega \subset \mathbb{R}^N$, if
$\phi_1 \le \phi_0$ with $\phi_1 > 0$ a.e. on $\Omega$ are equilibria of $T_1, T_0$ and
$T_1(t - s) u_0 \le S(t, s) u_1 \le T_0(t - s) u_2$ holds for $s \le t$ and $u_0 \le u_1 \le u_2$,
then any evolution process $S$ with compact pullback attractor $A$ admits a past-bounded positive
non-autonomous equilibrium $\xi$ confined to $A(\cdot) \cap X_1^+$. -/
theorem exists_nonautonomousEquilibrium_of_comparison
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {T₁ T₀ : ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    {S : ℝ → ℝ → TauCeti.Wkp0 volume Ω 2 m → TauCeti.Wkp0 volume Ω 2 m}
    (hS : Dynamics.Semigroup.IsEvolutionProcess S)
    {A : ℝ → Set (TauCeti.Wkp0 volume Ω 2 m)}
    (hA : Dynamics.Semigroup.IsCompactPullbackAttractor S A)
    {φ₁ φ₀ : TauCeti.Wkp0 volume Ω 2 m}
    (hφ : φ₁ ≤ φ₀)
    (hφ₁_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      0 < wkp0ValueL2 N m Ω φ₁ x)
    (hT₁ : ∀ τ : ℝ, 0 ≤ τ → T₁ τ φ₁ = φ₁)
    (hT₀ : ∀ τ : ℝ, 0 ≤ τ → T₀ τ φ₀ = φ₀)
    (hcomp : ∀ ⦃s t : ℝ⦄, s ≤ t → ∀ ⦃u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m⦄,
      u₀ ≤ u₁ → u₁ ≤ u₂ → T₁ (t - s) u₀ ≤ S t s u₁ ∧ S t s u₁ ≤ T₀ (t - s) u₂) :
    ∃ ξ : ℝ → TauCeti.Wkp0 volume Ω 2 m,
      (∀ r : ℝ, ξ r ∈ A r ∧ φ₁ ≤ ξ r ∧ ξ r ≤ φ₀) ∧
      Dynamics.Semigroup.IsPastBoundedFamily (fun r ↦ {ξ r}) ∧
      IsNonautonomousEquilibrium N m Ω S ξ :=
  exists_nonautonomousEquilibrium_mem_cone hΩ_ne hS hA hφ hφ₁_pos
    (mapsTo_wkp0OrderInterval_of_comparison hT₁ hT₀ hcomp)

end PullbackAttractorX1Plus

end Papers.arxiv_2507_20257
