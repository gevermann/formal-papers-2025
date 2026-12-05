module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Martinez-del-Rio, Robert S. MacKay,
   "Numerical tests of formulae for volume enclosed by flux surfaces of integrable magnetic
   fields", arXiv:2510.01957 (v1), https://arxiv.org/abs/2510.01957, DOI:
   https://doi.org/10.3390/math13233772. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2510_01957.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Arnol'd–Liouville Coordinates, Volume-Form Identity (Eq. (6)), and Theorem 3'

Formalization of the Arnol'd–Liouville $\mathbb{R}^2$-action and period lattice
(Sections 2.2–2.3, lines 189–190, 219–221), the key volume-form identity
$\Omega = -(\Delta/\rho)\, d\theta_1 \wedge d\theta_2 \wedge d\Psi$ (eq. (6),
lines 236–244), **Theorem 3'** (`\label{thm3'}`, lines 229–246), convergence of the $q \times q$
lattice subdivision average $\langle 1/\rho \rangle_q \to 1/\hat{\rho}(\Psi)$ (line 224), and
specializations to **Theorems 3, 2, 1** and periodic **Theorem 3'** in David Martinez-del-Rio and
Robert S. MacKay, *Numerical tests of formulae for volume enclosed by flux surfaces of integrable
magnetic fields* (`arXiv:2510.01957v1`).

## Main declarations

- `Papers.arxiv_2510_01957.alTorusFlow`, `Papers.arxiv_2510_01957.alTorusFlow_zero`,
  `Papers.arxiv_2510_01957.alTorusFlow_add`,
  `Papers.arxiv_2510_01957.alTorusFlow_eq_self_iff_mem_lattice`: $\mathbb{R}^2$-action generated
  by $(u, B/\rho)$ on $\mathbb{T}^2 \times \mathbb{R}$ and period lattice characterization.
- `Papers.arxiv_2510_01957.alCoordVolumeForm_apply_frame`,
  `Papers.arxiv_2510_01957.volumeForm_eq_det_div_density_wedge`,
  `Papers.arxiv_2510_01957.not_volumeForm_eq_pos_det_div_density_wedge`,
  `Papers.arxiv_2510_01957.alVolumeDensity_eq_det_div_density`: **Key Volume-Form Identity**
  (eq. (6)), derived directly from $\iota_u \beta = d\Psi$ and
  $\iota_n d\Psi = 1$, together with a disproof of the unsigned $+$-variant under left-contraction.
- `Papers.arxiv_2510_01957.fluxShellVolume`,
  `Papers.arxiv_2510_01957.volume_between_fluxSurfaces_thm3Prime`,
  `Papers.arxiv_2510_01957.hasDerivAt_enclosedVolume_thm3Prime`: coordinate-integral factoring
  lemmas used by the 3-form volume theorems.
- `hasDerivAt_enclosedVolume_thm3Prime_of_volumeForm`: **Theorem 3'**: $dV/d\Psi =
  \Delta(\Psi)/\hat{\rho}(\Psi)$ derived directly from the 3-form
  $\Omega$.
- `Papers.arxiv_2510_01957.harmonicDensitySampleAvg`,
  `Papers.arxiv_2510_01957.tendsto_harmonicDensitySampleAvg`: convergence of the $q \times q$
  lattice subdivision average $\langle 1/\rho \rangle_q \to 1/\hat{\rho}(\Psi)$ as $q \to \infty$.
- `Papers.arxiv_2510_01957.hasDerivAt_enclosedVolume_thm3`,
  `Papers.arxiv_2510_01957.hasDerivAt_enclosedVolume_thm2`,
  `Papers.arxiv_2510_01957.hasDerivAt_enclosedVolume_thm1`,
  `Papers.arxiv_2510_01957.hasDerivAt_enclosedVolume_thm3Prime_periodic`,
  `Papers.arxiv_2510_01957.nonvacuity_alVolumeFormula_example`: 3-form specializations to
  **Theorems 3, 2, 1**, periodic **Theorem 3'**, and an explicit non-vacuity witness on
  $\mathbb{T}^2 \times \mathbb{R}$.

## Formalization notes

- **Eq. (6) sign under left interior contraction (`main.tex:236-243`, `arXiv:2510.01957v1`)**:
  Under the standard left-contraction convention $(\iota_X \alpha)(v) = \alpha(X, v)$, the
  hypotheses $\iota_u(\iota_B \Omega) = d\Psi$ and $\iota_n d\Psi = 1$ force
  $\Omega(u, B, n) = -\Omega(B, u, n) = -1$, so the volume-form identity reads
  $\Omega = -(\Delta/\rho)\, d\theta_1 \wedge d\theta_2 \wedge d\Psi$
  (`volumeForm_eq_det_div_density_wedge`) rather than the literal $+$-signed identity
  $\Omega = (\Delta/\rho)\, d\theta_1 \wedge d\theta_2 \wedge d\Psi$. The literal $+$-signed
  version is refuted under standard Lean axioms on a non-degenerate witness in
  `Papers.arxiv_2510_01957.not_volumeForm_eq_pos_det_div_density_wedge`, and all downstream
  volume theorems integrate the oriented positive density $-\Omega(\partial_{\theta_1},
  \partial_{\theta_2}, \partial_\Psi) = \Delta/\rho$.
-/

public section

namespace Papers.arxiv_2510_01957

open Bundle Filter Manifold MeasureTheory Module Set TauCeti Topology intervalIntegral
open scoped ContDiff Manifold

/-! ### Arnol'd–Liouville $\mathbb{R}^2$-Action and Period Lattice (Lines 189–190, 219–221) -/

section ArnoldLiouvilleAction

/-- Linear $\mathbb{R}^2$-action $\phi_t(\theta, \Psi) = (\theta + t_0 \omega_u(\Psi) +
t_1 \omega_v(\Psi), \Psi)$ generated by commuting fields $(u, B/\rho)$ on `ALFoliatedSpace`. -/
noncomputable def alTorusFlow (ωu ωv : ℝ → Fin 2 → ℝ) (t : Fin 2 → ℝ)
    (x : ALFoliatedSpace) : ALFoliatedSpace :=
  ((fun i : Fin 2 ↦ x.1 i + ↑(t 0 * ωu x.2 i + t 1 * ωv x.2 i)), x.2)

/-- Identity law $\phi_0(x) = x$ for `alTorusFlow`. -/
@[simp] theorem alTorusFlow_zero (ωu ωv : ℝ → Fin 2 → ℝ) (x : ALFoliatedSpace) :
    alTorusFlow ωu ωv 0 x = x := by
  ext i <;> simp [alTorusFlow]

/-- Additivity law $\phi_{s + t}(x) = \phi_s(\phi_t(x))$ for `alTorusFlow`. -/
theorem alTorusFlow_add (ωu ωv : ℝ → Fin 2 → ℝ) (s t : Fin 2 → ℝ) (x : ALFoliatedSpace) :
    alTorusFlow ωu ωv (s + t) x = alTorusFlow ωu ωv s (alTorusFlow ωu ωv t x) := by
  ext i
  · dsimp [alTorusFlow]; simp only [add_mul, AddCircle.coe_add]; abel
  · rfl

/-- **Period Lattice Characterization (lines 189–190, 220)**: if the frequency matrix
`𝒱(Ψ) = !![ωu Ψ 0, ωv Ψ 0; ωu Ψ 1, ωv Ψ 1]` has inverse `𝒯(Ψ)`, then
`alTorusFlow ωu ωv t (θ, Ψ) = (θ, Ψ)` iff `t` lies in the integer lattice `𝒯(Ψ) ℤ²`. -/
theorem alTorusFlow_eq_self_iff_mem_lattice (ωu ωv : ℝ → Fin 2 → ℝ)
    (𝒯 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Ψ : ℝ)
    (hVT : !![ωu Ψ 0, ωv Ψ 0; ωu Ψ 1, ωv Ψ 1] * 𝒯 Ψ = 1)
    (hTV : 𝒯 Ψ * !![ωu Ψ 0, ωv Ψ 0; ωu Ψ 1, ωv Ψ 1] = 1)
    (t : Fin 2 → ℝ) (θ : ALToroidalLeaf) :
    alTorusFlow ωu ωv t (θ, Ψ) = (θ, Ψ) ↔
      ∃ k : Fin 2 → ℤ, t = Matrix.mulVec (𝒯 Ψ) (fun i ↦ (k i : ℝ)) := by
  set V : Matrix (Fin 2) (Fin 2) ℝ := !![ωu Ψ 0, ωv Ψ 0; ωu Ψ 1, ωv Ψ 1]
  have hadd0 (a b : AddCircle (1 : ℝ)) : a + b = a ↔ b = 0 :=
    ⟨fun h ↦ by simpa using congrArg (-a + ·) h, fun h ↦ by simp [h]⟩
  have hcoord : alTorusFlow ωu ωv t (θ, Ψ) = (θ, Ψ) ↔
      ∀ i : Fin 2, ∃ kᵢ : ℤ, (kᵢ : ℝ) = t 0 * ωu Ψ i + t 1 * ωv Ψ i := by
    simp only [alTorusFlow, Prod.mk.injEq, and_true, funext_iff, hadd0]
    refine forall_congr' fun i ↦ ?_
    rw [AddCircle.coe_eq_zero_iff]; simp only [zsmul_eq_mul, mul_one]
  rw [hcoord]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ i ↦ ?_⟩
  · choose k hk using h; refine ⟨k, ?_⟩
    have hVt : Matrix.mulVec V t = fun i ↦ (k i : ℝ) := by
      ext i; fin_cases i <;> simp [V, Matrix.mulVec, dotProduct, hk] <;> ring
    calc t = Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) t := (Matrix.one_mulVec t).symm
      _ = Matrix.mulVec (𝒯 Ψ * V) t := by rw [hTV]
      _ = Matrix.mulVec (𝒯 Ψ) (Matrix.mulVec V t) := (Matrix.mulVec_mulVec t (𝒯 Ψ) V).symm
      _ = Matrix.mulVec (𝒯 Ψ) (fun i ↦ (k i : ℝ)) := by rw [hVt]
  · refine ⟨k i, ?_⟩
    have hVt : Matrix.mulVec V t = fun j ↦ (k j : ℝ) := by
      rw [hk, Matrix.mulVec_mulVec, hVT, Matrix.one_mulVec]
    have hi := congrFun hVt i
    fin_cases i <;> simp [V, Matrix.mulVec, dotProduct] at hi ⊢ <;> linarith

end ArnoldLiouvilleAction

/-! ### Key Volume-Form Identity in Arnol'd–Liouville Coordinates (Eq. (6)) -/

section KeyIdentity

private theorem wedge_one_one_one_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (θ₀ θ₁ θ₂ : SmoothForm I M ℝ 1) (x : M) (v : Fin 3 → TangentSpace I x) :
    (SmoothForm.wedge (SmoothForm.wedge θ₀ θ₁) θ₂).1 x v =
      θ₀.1 x ![v 0] * θ₁.1 x ![v 1] * θ₂.1 x ![v 2] -
      θ₀.1 x ![v 0] * θ₁.1 x ![v 2] * θ₂.1 x ![v 1] -
      θ₀.1 x ![v 1] * θ₁.1 x ![v 0] * θ₂.1 x ![v 2] +
      θ₀.1 x ![v 1] * θ₁.1 x ![v 2] * θ₂.1 x ![v 0] +
      θ₀.1 x ![v 2] * θ₁.1 x ![v 0] * θ₂.1 x ![v 1] -
      θ₀.1 x ![v 2] * θ₁.1 x ![v 1] * θ₂.1 x ![v 0] := by
  have h1 (f : Fin 1 → TangentSpace I x) : f = ![f 0] := by ext i; fin_cases i; rfl
  have h2 (f : Fin 2 → TangentSpace I x) : f = ![f 0, f 1] := by ext i; fin_cases i <;> rfl
  have ha0 (a : Fin 2) (σ : Equiv.Perm (Fin 1)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 0 = a := Equiv.Perm.decomposeFin_symm_apply_zero a σ
  have hw11 (u : Fin 2 → TangentSpace I x) : (SmoothForm.wedge θ₀ θ₁).1 x u =
      θ₀.1 x ![u 0] * θ₁.1 x ![u 1] - θ₀.1 x ![u 1] * θ₁.1 x ![u 0] := by
    rw [SmoothForm.wedge_apply, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
      Fin.sum_univ_one]
    simp [h1, ha0, smul_eq_mul]; ring
  have hb0 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 0 = a := Equiv.Perm.decomposeFin_symm_apply_zero a σ
  have hb1 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 1 = (Equiv.swap 0 a) (σ 0).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ σ a 0
  have hb2 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (a, σ) 2 = (Equiv.swap 0 a) (σ 1).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ σ a 1
  have hsw01 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := rfl
  have hsw02 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := rfl
  rw [SmoothForm.wedge_apply, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one]
  simp [h2, h1, hw11, hb0, hb1, hb2, hsw01, hsw02, smul_eq_mul]; ring

/-- Evaluation of `alCoordVolumeForm = dθ₁ ∧ dθ₂ ∧ dΨ` on three tangent vectors `(w₀, w₁, w₂)`
with `w₀.2 = 0`, `w₁.2 = 0`, and `w₂.2 = 1` equals `w₀.1 0 * w₁.1 1 - w₀.1 1 * w₁.1 0`. -/
theorem alCoordVolumeForm_apply_frame (x : ALFoliatedSpace)
    (w₀ w₁ w₂ : TangentSpace alModelWithCorners x)
    (hw₀ : w₀.2 = 0) (hw₁ : w₁.2 = 0) (hw₂ : w₂.2 = 1) :
    alCoordVolumeForm.1 x ![w₀, w₁, w₂] = w₀.1 0 * w₁.1 1 - w₀.1 1 * w₁.1 0 := by
  rw [alCoordVolumeForm_def, wedge_one_one_one_apply]
  simp [alAngleForm_apply, alFluxForm_apply, hw₀, hw₁, hw₂]; ring

private theorem alt3_eq_on_basis_tuples {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α₁ α₂ : V [⋀^Fin 3]→L[ℝ] ℝ) (e : Fin 3 → V) (he : α₁ e = α₂ e) (i j k : Fin 3) :
    α₁ ![e i, e j, e k] = α₂ ![e i, e j, e k] := by
  have hperm (σ : Equiv.Perm (Fin 3)) : α₁ (e ∘ σ) = α₂ (e ∘ σ) := by
    change α₁.toAlternatingMap (e ∘ σ) = α₂.toAlternatingMap (e ∘ σ)
    rw [α₁.toAlternatingMap.map_perm, α₂.toAlternatingMap.map_perm]
    change Equiv.Perm.sign σ • α₁ e = Equiv.Perm.sign σ • α₂ e; rw [he]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    try (rw [α₁.map_eq_zero_of_eq _ (i := 0) (j := 1) (by rfl) (by decide),
      α₂.map_eq_zero_of_eq _ (i := 0) (j := 1) (by rfl) (by decide)])
    try (rw [α₁.map_eq_zero_of_eq _ (i := 0) (j := 2) (by rfl) (by decide),
      α₂.map_eq_zero_of_eq _ (i := 0) (j := 2) (by rfl) (by decide)])
    try (rw [α₁.map_eq_zero_of_eq _ (i := 1) (j := 2) (by rfl) (by decide),
      α₂.map_eq_zero_of_eq _ (i := 1) (j := 2) (by rfl) (by decide)])
  · convert hperm 1 using 2 <;> { ext m; fin_cases m <;> rfl }
  · convert hperm (Equiv.swap 1 2) using 2 <;> { ext m; fin_cases m <;> rfl }
  · convert hperm (Equiv.swap 0 1) using 2 <;> { ext m; fin_cases m <;> rfl }
  · convert hperm (Equiv.swap 0 1 * Equiv.swap 1 2) using 2 <;> { ext m; fin_cases m <;> rfl }
  · convert hperm (Equiv.swap 1 2 * Equiv.swap 0 1) using 2 <;> { ext m; fin_cases m <;> rfl }
  · convert hperm (Equiv.swap 0 2) using 2 <;> { ext m; fin_cases m <;> rfl }

private theorem alt3_expand_triple {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 3]→L[ℝ] ℝ) (e : Fin 3 → V) (c₀ c₁ c₂ : Fin 3 → ℝ) :
    α ![c₀ 0 • e 0 + c₀ 1 • e 1 + c₀ 2 • e 2, c₁ 0 • e 0 + c₁ 1 • e 1 + c₁ 2 • e 2,
        c₂ 0 • e 0 + c₂ 1 • e 1 + c₂ 2 • e 2] =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (c₀ i * c₁ j * c₂ k) * α ![e i, e j, e k] := by
  have h0 (a b c y z : V) : α ![a + b + c, y, z] = α ![a, y, z] + α ![b, y, z] + α ![c, y, z] := by
    have ha := α.map_update_add ![0, y, z] 0 (a + b) c
    have hb := α.map_update_add ![0, y, z] 0 a b
    have hu (v : V) : Function.update (![0, y, z] : Fin 3 → V) 0 v = ![v, y, z] := by
      ext m; fin_cases m <;> rfl
    rw [hu, hu, hu] at ha; rw [hu, hu, hu] at hb; rw [ha, hb]
  have h1 (x a b c z : V) : α ![x, a + b + c, z] = α ![x, a, z] + α ![x, b, z] + α ![x, c, z] := by
    have ha := α.map_update_add ![x, 0, z] 1 (a + b) c
    have hb := α.map_update_add ![x, 0, z] 1 a b
    have hu (v : V) : Function.update (![x, 0, z] : Fin 3 → V) 1 v = ![x, v, z] := by
      ext m; fin_cases m <;> rfl
    rw [hu, hu, hu] at ha; rw [hu, hu, hu] at hb; rw [ha, hb]
  have h2 (x y a b c : V) : α ![x, y, a + b + c] = α ![x, y, a] + α ![x, y, b] + α ![x, y, c] := by
    have ha := α.map_update_add ![x, y, 0] 2 (a + b) c
    have hb := α.map_update_add ![x, y, 0] 2 a b
    have hu (v : V) : Function.update (![x, y, 0] : Fin 3 → V) 2 v = ![x, y, v] := by
      ext m; fin_cases m <;> rfl
    rw [hu, hu, hu] at ha; rw [hu, hu, hu] at hb; rw [ha, hb]
  have hs0 (r : ℝ) (a y z : V) : α ![r • a, y, z] = r * α ![a, y, z] := by
    have h := α.map_update_smul ![0, y, z] 0 r a
    have hu (v : V) : Function.update (![0, y, z] : Fin 3 → V) 0 v = ![v, y, z] := by
      ext m; fin_cases m <;> rfl
    rw [hu, hu, smul_eq_mul] at h; exact h
  have hs1 (r : ℝ) (x a z : V) : α ![x, r • a, z] = r * α ![x, a, z] := by
    have h := α.map_update_smul ![x, 0, z] 1 r a
    have hu (v : V) : Function.update (![x, 0, z] : Fin 3 → V) 1 v = ![x, v, z] := by
      ext m; fin_cases m <;> rfl
    rw [hu, hu, smul_eq_mul] at h; exact h
  have hs2 (r : ℝ) (x y a : V) : α ![x, y, r • a] = r * α ![x, y, a] := by
    have h := α.map_update_smul ![x, y, 0] 2 r a
    have hu (v : V) : Function.update (![x, y, 0] : Fin 3 → V) 2 v = ![x, y, v] := by
      ext m; fin_cases m <;> rfl
    rw [hu, hu, smul_eq_mul] at h; exact h
  simp only [Fin.sum_univ_three, h0, h1, h2, hs0, hs1, hs2]; ring

/-- **Key Volume-Form Identity (eq. (6), lines 236–244)**:
On `ALFoliatedSpace`, if `ι_u β = dΨ`, `ι_n dΨ = 1`, and the `(θ₁, θ₂)` components of `u` and
`v = ρ⁻¹ • B` form a `2 × 2` matrix `𝒱(x)` inverse to the period lattice generator matrix
`𝒯(x)` with `Δ(x) = det 𝒯(x)`, then `Ω = -(Δ / ρ) • (dθ₁ ∧ dθ₂ ∧ dΨ)` (with the minus sign
reflecting the left-contraction convention `(ι_X α)(v) = α(X, v)` in coordinates `(θ₁, θ₂, Ψ)`,
where `ι_u ι_{B/ρ} ι_n (dθ₁ ∧ dθ₂ ∧ dΨ) = -det 𝒱 = -1 / Δ`). -/
theorem volumeForm_eq_det_div_density_wedge
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
    (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
    (ρ Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
    (hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0)
    (h_ham : (fluxForm Ω B).interior u = alFluxForm)
    (hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1)
    (h_inv : ∀ x : ALFoliatedSpace,
      let V : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1]
      ∃ T : Matrix (Fin 2) (Fin 2) ℝ, V * T = 1 ∧ Matrix.det T = Δ x) :
    Ω = -(Δ * smoothInv ρ hρ) • alCoordVolumeForm := by
  have hu_flux : ∀ x : ALFoliatedSpace, (u x).2 = 0 := fun x ↦ by
    have hself := SmoothForm.interior_self (fluxForm Ω B) u; rw [h_ham] at hself
    have hx := congrArg (fun η : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 0 ↦ η.1 x 0) hself
    rwa [SmoothForm.interior_apply, alFluxForm_apply] at hx
  have hB_flux : ∀ x : ALFoliatedSpace, (B x).2 = 0 := fun x ↦ by
    have hswap : ((fluxForm Ω B).interior u).interior B = 0 := by
      rw [fluxForm_def, SmoothForm.interior_swap, SmoothForm.interior_self,
        SmoothForm.interior_zero, neg_zero]
    rw [h_ham] at hswap
    have hx := congrArg (fun η : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 0 ↦ η.1 x 0) hswap
    rwa [SmoothForm.interior_apply, alFluxForm_apply] at hx
  have hn_flux : ∀ x : ALFoliatedSpace, (n x).2 = 1 := fun x ↦ by
    have hx := congrArg (fun η : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 0 ↦ η.1 x 0) hnΨ
    rw [SmoothForm.interior_apply, alFluxForm_apply, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply] at hx
    simpa using hx
  have huBΩ : ∀ x : ALFoliatedSpace, Ω.1 x ![u x, B x, n x] = -1 := fun x ↦ by
    have hx := congrArg (fun η : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 0 ↦ η.1 x 0) hnΨ
    rw [← h_ham, SmoothForm.interior_apply, SmoothForm.interior_apply, fluxForm_apply,
      SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] at hx
    have hvec : Matrix.vecCons (B x) (Matrix.vecCons (u x) (Matrix.vecCons (n x)
        (0 : Fin 0 → TangentSpace alModelWithCorners x))) = ![B x, u x, n x] := by
      ext i; fin_cases i <;> rfl
    rw [hvec] at hx
    have hswap := (Ω.1 x).map_swap ![B x, u x, n x] (by decide : (0 : Fin 3) ≠ 1)
    have hvec2 : (![B x, u x, n x] ∘ Equiv.swap (0 : Fin 3) 1) = ![u x, B x, n x] := by
      ext i; fin_cases i <;> rfl
    rw [hvec2] at hswap
    change Ω.1 x ![u x, B x, n x] = -Ω.1 x ![B x, u x, n x] at hswap
    rw [hswap, hx]; rfl
  ext x w
  obtain ⟨T, hVT, hdetT⟩ := h_inv x
  set V : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1]
  have hdet_prod : Matrix.det V * Matrix.det T = 1 := by
    rw [← Matrix.det_mul, hVT, Matrix.det_one]
  have hdetV_eq : Matrix.det V = (Δ x)⁻¹ := by
    rw [← hdetT]; exact eq_inv_of_mul_eq_one_left hdet_prod
  let e : Fin 3 → TangentSpace alModelWithCorners x := ![u x, (ρ x)⁻¹ • B x, n x]
  have hv1 : ((ρ x)⁻¹ • B x).2 = 0 := by
    change (ρ x)⁻¹ * (B x).2 = 0; rw [hB_flux x, mul_zero]
  have hΩ_frame : Ω.1 x e = -(ρ x)⁻¹ := by
    have hupd : Function.update (![u x, B x, n x] : Fin 3 → TangentSpace alModelWithCorners x)
        1 ((ρ x)⁻¹ • B x) = ![u x, (ρ x)⁻¹ • B x, n x] := by ext m; fin_cases m <;> rfl
    have hupd_self : Function.update (![u x, B x, n x] : Fin 3 → TangentSpace alModelWithCorners x)
        1 (B x) = ![u x, B x, n x] := by ext m; fin_cases m <;> rfl
    have hsmul := (Ω.1 x).map_update_smul ![u x, B x, n x] 1 (ρ x)⁻¹ (B x)
    rw [hupd, hupd_self] at hsmul; dsimp [e]
    rw [hsmul, huBΩ x, smul_eq_mul, mul_neg_one]
  have hrhs_frame : ((-(Δ * smoothInv ρ hρ) • alCoordVolumeForm).1 x e) = -(ρ x)⁻¹ := by
    rw [SmoothForm.smul_contMDiffMap_apply, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul,
      Pi.neg_apply, Pi.mul_apply, smoothInv_apply, smul_eq_mul]
    have hcoord := alCoordVolumeForm_apply_frame x (u x) ((ρ x)⁻¹ • B x) (n x)
      (hu_flux x) hv1 (hn_flux x)
    dsimp [e]; rw [hcoord]
    have hdetV_expand' : (u x).1 0 * ((ρ x)⁻¹ • B x).1 1 - (u x).1 1 * ((ρ x)⁻¹ • B x).1 0 =
        Matrix.det V := by
      dsimp [V]; rw [Matrix.det_fin_two]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      change (u x).1 0 * ((ρ x)⁻¹ * (B x).1 1) - (u x).1 1 * ((ρ x)⁻¹ * (B x).1 0) = _; ring
    rw [hdetV_expand', hdetV_eq]
    have hΔ_ne : Δ x ≠ 0 := by rw [← hdetT]; exact right_ne_zero_of_mul_eq_one hdet_prod
    field_simp [hΔ_ne, hρ x]
  have hv_det : V 1 1 * V 0 0 - V 0 1 * V 1 0 ≠ 0 := by
    have hd : Matrix.det V = V 1 1 * V 0 0 - V 0 1 * V 1 0 := by rw [Matrix.det_fin_two]; ring
    rw [← hd]; exact left_ne_zero_of_mul_eq_one hdet_prod
  let e' : Fin 3 → ALModelTangent := e
  let coeff (z : ALModelTangent) : Fin 3 → ℝ :=
    let y₀ := z.1 0 - z.2 * (n x).1 0
    let y₁ := z.1 1 - z.2 * (n x).1 1
    let D := V 0 0 * V 1 1 - V 0 1 * V 1 0
    ![(V 1 1 * y₀ - V 0 1 * y₁) / D, (-V 1 0 * y₀ + V 0 0 * y₁) / D, z.2]
  have hexpand (z : ALModelTangent) :
      z = coeff z 0 • e' 0 + coeff z 1 • e' 1 + coeff z 2 • e' 2 := by
    apply Prod.ext
    · funext i; fin_cases i
      · simp only [Fin.zero_eta, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Prod.smul_fst,
          Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change z.1 0 = _ * V 0 0 + _ * V 0 1 + z.2 * (n x).1 0; field_simp [hv_det]; ring
      · simp only [Fin.mk_one, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Prod.smul_fst,
          Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change z.1 1 = _ * V 1 0 + _ * V 1 1 + z.2 * (n x).1 1; field_simp [hv_det]; ring
    · change z.2 = coeff z 0 * (e' 0).2 + coeff z 1 * (e' 1).2 + coeff z 2 * (e' 2).2
      have h0 : (e' 0).2 = 0 := hu_flux x; have h1 : (e' 1).2 = 0 := hv1
      have h2 : (e' 2).2 = 1 := hn_flux x; rw [h0, h1, h2]; simp [coeff]
  let w' : Fin 3 → ALModelTangent := w
  have hw_eq : w' =
      ![coeff (w' 0) 0 • e' 0 + coeff (w' 0) 1 • e' 1 + coeff (w' 0) 2 • e' 2,
        coeff (w' 1) 0 • e' 0 + coeff (w' 1) 1 • e' 1 + coeff (w' 1) 2 • e' 2,
        coeff (w' 2) 0 • e' 0 + coeff (w' 2) 1 • e' 1 + coeff (w' 2) 2 • e' 2] := by
    funext m; fin_cases m <;> dsimp only <;> exact hexpand _
  let α₁ : ALModelTangent [⋀^Fin 3]→L[ℝ] ℝ := Ω.1 x
  let α₂ : ALModelTangent [⋀^Fin 3]→L[ℝ] ℝ := (-(Δ * smoothInv ρ hρ) • alCoordVolumeForm).1 x
  change α₁ w' = α₂ w'
  rw [hw_eq, alt3_expand_triple α₁ e', alt3_expand_triple α₂ e']
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [alt3_eq_on_basis_tuples α₁ α₂ e' (hΩ_frame.trans hrhs_frame.symm) i j k]

end KeyIdentity

/-! ### Theorem 3' ($\label{thm3'}$, Section 2.3) -/

section TheoremThreePrime

/-- Under the hypotheses of `volumeForm_eq_det_div_density_wedge` (eq. (6)), evaluating `Ω` on
`(∂_{θ₁}, ∂_{θ₂}, ∂_Ψ)` gives `-(Δ(Ψ) / ρ(θ₁, θ₂, Ψ))`. -/
theorem alVolumeDensity_eq_det_div_density
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
    (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
    (ρ Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
    (hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0)
    (h_ham : (fluxForm Ω B).interior u = alFluxForm)
    (hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1)
    (h_inv : ∀ x : ALFoliatedSpace,
      let V : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1]
      ∃ T : Matrix (Fin 2) (Fin 2) ℝ, V * T = 1 ∧ Matrix.det T = Δ x)
    (θ₁ θ₂ Ψ : ℝ) :
    let pt : ALFoliatedSpace :=
      ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ)) else (θ₂ : AddCircle (1 : ℝ))), Ψ)
    alVolumeDensity Ω θ₁ θ₂ Ψ = -(Δ pt / ρ pt) := by
  intro pt
  have hkey := volumeForm_eq_det_div_density_wedge Ω B u n ρ Δ hρ h_ham hnΨ h_inv
  let w₀ : TangentSpace alModelWithCorners pt := ((Pi.single 0 1 : Fin 2 → ℝ), 0)
  let w₁ : TangentSpace alModelWithCorners pt := ((Pi.single 1 1 : Fin 2 → ℝ), 0)
  let w₂ : TangentSpace alModelWithCorners pt := ((0 : Fin 2 → ℝ), 1)
  rw [alVolumeDensity_def]; change Ω.1 pt ![w₀, w₁, w₂] = -(Δ pt / ρ pt)
  rw [hkey, SmoothForm.smul_contMDiffMap_apply,
    alCoordVolumeForm_apply_frame pt w₀ w₁ w₂ rfl rfl rfl]
  simp [w₀, w₁, div_eq_mul_inv]

/-- Coordinate-integral representation of the flux shell volume
`V(Ψ₁) - V(Ψ₀) = ∫_{Ψ₀}^{Ψ₁} ∫_0^1 ∫_0^1 (Δ(Ψ) / ρ(θ₁, θ₂, Ψ)) dθ₂ dθ₁ dΨ`, used as a
factoring helper by the 3-form volume theorems. -/
noncomputable def fluxShellVolume (Δ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (Ψ₀ Ψ₁ : ℝ) : ℝ :=
  ∫ Ψ in Ψ₀..Ψ₁, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, (Δ Ψ / ρ θ₁ θ₂ Ψ)

/-- Coordinate-integral factoring lemma: pulls the surface function `Δ(Ψ)` out of the
toroidal `(θ₁, θ₂)` integral to rewrite `fluxShellVolume Δ ρ Ψ₀ Ψ₁` as
`∫_{Ψ₀}^{Ψ₁} (Δ(Ψ) / ρ̂(Ψ)) dΨ`. -/
theorem volume_between_fluxSurfaces_thm3Prime (Δ : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (Ψ₀ Ψ₁ : ℝ) :
    fluxShellVolume Δ ρ Ψ₀ Ψ₁ = ∫ Ψ in Ψ₀..Ψ₁, Δ Ψ / harmonicDensity ρ Ψ := by
  dsimp [fluxShellVolume]; congr 1; ext Ψ
  have hdiv : (fun θ₁ ↦ ∫ θ₂ in (0 : ℝ)..1, Δ Ψ / ρ θ₁ θ₂ Ψ) =
      fun θ₁ ↦ Δ Ψ * ∫ θ₂ in (0 : ℝ)..1, (1 / ρ θ₁ θ₂ Ψ) := by
    ext θ₁; have h1 : (fun θ₂ ↦ Δ Ψ / ρ θ₁ θ₂ Ψ) = fun θ₂ ↦ Δ Ψ * (1 / ρ θ₁ θ₂ Ψ) := by ext θ₂; ring
    rw [h1, intervalIntegral.integral_const_mul]
  rw [hdiv, intervalIntegral.integral_const_mul, div_eq_mul_one_div, one_div_harmonicDensity,
    harmonicDensityInv_def]

/-- Coordinate-integral differentiation helper used by the 3-form volume theorems: if
`Ψ ↦ Δ(Ψ) / ρ̂(Ψ)` is continuous, then `d/dΨ (fluxShellVolume Δ ρ Ψ₀ Ψ) = Δ(Ψ) / ρ̂(Ψ)`. -/
theorem hasDerivAt_enclosedVolume_thm3Prime {Δ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ → ℝ}
    (hcont : Continuous (fun Ψ ↦ Δ Ψ * harmonicDensityInv ρ Ψ)) (Ψ₀ Ψ₁ : ℝ) :
    HasDerivAt (fun Ψ ↦ fluxShellVolume Δ ρ Ψ₀ Ψ) (Δ Ψ₁ / harmonicDensity ρ Ψ₁) Ψ₁ := by
  have heq : (fun Ψ ↦ fluxShellVolume Δ ρ Ψ₀ Ψ) =
      fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, Δ Ψ' * harmonicDensityInv ρ Ψ' := by
    ext Ψ; rw [volume_between_fluxSurfaces_thm3Prime]
    congr 1; ext Ψ'; rw [div_eq_mul_one_div, one_div_harmonicDensity]
  rw [heq, div_eq_mul_one_div, one_div_harmonicDensity]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable Ψ₀ Ψ₁)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private theorem continuous_harmonicDensityInv_of_smooth
    (ρ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
    (hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0) :
    Continuous (fun Ψ ↦ harmonicDensityInv
      (fun θ₁ θ₂ Ψ' ↦ ρ ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
        else (θ₂ : AddCircle (1 : ℝ))), Ψ')) Ψ) := by
  let g : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
    1 / ρ ((fun i : Fin 2 ↦ if i = 0 then (p.1.2 : AddCircle (1 : ℝ))
      else (p.2 : AddCircle (1 : ℝ))), p.1.1)
  have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      ((fun i : Fin 2 ↦ if i = 0 then (p.1.2 : AddCircle (1 : ℝ))
        else (p.2 : AddCircle (1 : ℝ))), p.1.1)) := by
    refine Continuous.prodMk ?_ (continuous_fst.comp continuous_fst)
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact QuotientAddGroup.continuous_mk.comp (continuous_snd.comp continuous_fst)
    · exact QuotientAddGroup.continuous_mk.comp continuous_snd
  have hg : Continuous g := by
    have hρg : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
        ρ ((fun i : Fin 2 ↦ if i = 0 then (p.1.2 : AddCircle (1 : ℝ))
          else (p.2 : AddCircle (1 : ℝ))), p.1.1)) := ρ.contMDiff.continuous.comp hmap
    exact continuous_const.div hρg fun p ↦ hρ _
  have h1 : Continuous (fun p : ℝ × ℝ ↦ ∫ θ₂ in (0 : ℝ)..1, g (p, θ₂)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
  have h2 : Continuous (fun Ψ : ℝ ↦ ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, g ((Ψ, θ₁), θ₂)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1
  simpa only [harmonicDensityInv_def, g] using h2

/-- **Theorem 3' derived directly from the 3-form identity**: integrating the oriented
volume density `-alVolumeDensity Ω` of an actual 3-form `Ω` satisfying
`volumeForm_eq_det_div_density_wedge` over `(θ₁, θ₂, Ψ) ∈ [0, 1]² × [Ψ₀, Ψ]` yields
`dV/dΨ = Δ₀(Ψ₁) / ρ̂(Ψ₁)`. -/
theorem hasDerivAt_enclosedVolume_thm3Prime_of_volumeForm
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
    (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
    (ρ Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
    (hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0)
    (h_ham : (fluxForm Ω B).interior u = alFluxForm)
    (hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1)
    (h_inv : ∀ x : ALFoliatedSpace,
      let V : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1]
      ∃ T : Matrix (Fin 2) (Fin 2) ℝ, V * T = 1 ∧ Matrix.det T = Δ x)
    (Δ₀ : ℝ → ℝ) (hΔ_surf : ∀ x : ALFoliatedSpace, Δ x = Δ₀ x.2)
    (Ψ₀ Ψ₁ : ℝ) :
    HasDerivAt
      (fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
        (-alVolumeDensity Ω θ₁ θ₂ Ψ'))
      (Δ₀ Ψ₁ / harmonicDensity
        (fun θ₁ θ₂ Ψ' ↦ ρ ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
          else (θ₂ : AddCircle (1 : ℝ))), Ψ')) Ψ₁) Ψ₁ := by
  let ρ₀ : ℝ → ℝ → ℝ → ℝ := fun θ₁ θ₂ Ψ' ↦
    ρ ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
      else (θ₂ : AddCircle (1 : ℝ))), Ψ')
  have hΔ₀_cont : Continuous Δ₀ := by
    have heq : Δ₀ = fun Ψ ↦ Δ ((0 : ALToroidalLeaf), Ψ) := by
      ext Ψ; exact (hΔ_surf ((0 : ALToroidalLeaf), Ψ)).symm
    rw [heq]
    exact Δ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont : Continuous (fun Ψ ↦ Δ₀ Ψ * harmonicDensityInv ρ₀ Ψ) :=
    hΔ₀_cont.mul (continuous_harmonicDensityInv_of_smooth ρ hρ)
  have hvol : (fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
      (-alVolumeDensity Ω θ₁ θ₂ Ψ')) = fluxShellVolume Δ₀ ρ₀ Ψ₀ := by
    ext Ψ; dsimp [fluxShellVolume, ρ₀]
    congr 1; ext Ψ'; congr 1; ext θ₁; congr 1; ext θ₂
    rw [alVolumeDensity_eq_det_div_density Ω B u n ρ Δ hρ h_ham hnΨ h_inv θ₁ θ₂ Ψ',
      neg_neg, hΔ_surf]
  rw [hvol]
  exact hasDerivAt_enclosedVolume_thm3Prime hcont Ψ₀ Ψ₁

end TheoremThreePrime

/-! ### Convergence of $q \times q$ Lattice Subdivision Average $\langle 1/\rho \rangle_q$ -/

section LatticeAverage

/-- `q × q` lattice subdivision average
`⟨1/ρ⟩_q = (1 / q²) ∑_{i=0}^{q-1} ∑_{j=0}^{q-1} (1 / ρ(θ₁₀ + i/q, θ₂₀ + j/q, Ψ))`
(Section 2.3, line 224). -/
noncomputable def harmonicDensitySampleAvg (ρ : ℝ → ℝ → ℝ → ℝ) (Ψ θ₁₀ θ₂₀ : ℝ) (q : ℕ) : ℝ :=
  ((q : ℝ) ^ 2)⁻¹ *
    ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
      (1 / ρ (θ₁₀ + (i : ℝ) / q) (θ₂₀ + (j : ℝ) / q) Ψ)

private theorem periodic_intervalIntegral_unit (g : ℝ → ℝ) (hper : ∀ x : ℝ, g (x + 1) = g x)
    (x₀ : ℝ) : ∫ x in x₀..(x₀ + 1), g x = ∫ x in (0 : ℝ)..1, g x := by
  simpa using Function.Periodic.intervalIntegral_add_eq hper x₀ 0

/-- **Convergence of the `q × q` lattice subdivision average (line 224)**: for a continuous
`1`-periodic function `(θ₁, θ₂) ↦ 1 / ρ(θ₁, θ₂, Ψ)` on `𝕋²`,
`lim_{q → ∞} ⟨1/ρ⟩_q = 1 / ρ̂(Ψ)`. -/
theorem tendsto_harmonicDensitySampleAvg {ρ : ℝ → ℝ → ℝ → ℝ} {Ψ : ℝ}
    (hcont : Continuous (fun p : ℝ × ℝ ↦ 1 / ρ p.1 p.2 Ψ))
    (hper₁ : ∀ θ₁ θ₂ : ℝ, 1 / ρ (θ₁ + 1) θ₂ Ψ = 1 / ρ θ₁ θ₂ Ψ)
    (hper₂ : ∀ θ₁ θ₂ : ℝ, 1 / ρ θ₁ (θ₂ + 1) Ψ = 1 / ρ θ₁ θ₂ Ψ)
    (θ₁₀ θ₂₀ : ℝ) :
    Tendsto (fun q : ℕ ↦ harmonicDensitySampleAvg ρ Ψ θ₁₀ θ₂₀ q)
      atTop (𝓝 (harmonicDensityInv ρ Ψ)) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ 1 / ρ (θ₁₀ + p.1) (θ₂₀ + p.2) Ψ
  have hg_cont : Continuous g :=
    hcont.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))
  have hg_int : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (x, y) = harmonicDensityInv ρ Ψ := by
    have hinner (x : ℝ) :
        ∫ y in (0 : ℝ)..1, g (x, y) = ∫ θ₂ in (0 : ℝ)..1, 1 / ρ (θ₁₀ + x) θ₂ Ψ := by
      have hshift : ∫ y in (0 : ℝ)..1, g (x, y) =
          ∫ θ₂ in (θ₂₀ + 0)..(θ₂₀ + 1), 1 / ρ (θ₁₀ + x) θ₂ Ψ :=
        intervalIntegral.integral_comp_add_left (fun θ₂ ↦ 1 / ρ (θ₁₀ + x) θ₂ Ψ) θ₂₀
      rw [hshift, add_zero, periodic_intervalIntegral_unit _ (fun θ₂ ↦ hper₂ (θ₁₀ + x) θ₂) θ₂₀]
    simp_rw [hinner]
    have houter : (∫ x in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1, 1 / ρ (θ₁₀ + x) θ₂ Ψ) =
        ∫ θ₁ in (θ₁₀ + 0)..(θ₁₀ + 1), ∫ θ₂ in (0 : ℝ)..1, 1 / ρ θ₁ θ₂ Ψ :=
      intervalIntegral.integral_comp_add_left (fun θ₁ ↦ ∫ θ₂ in (0 : ℝ)..1, 1 / ρ θ₁ θ₂ Ψ) θ₁₀
    rw [houter, add_zero, harmonicDensityInv_def]
    exact periodic_intervalIntegral_unit _ (fun θ₁ ↦ by congr 1; ext θ₂; exact hper₁ θ₁ θ₂) θ₁₀
  have huc : UniformContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, fun q hq ↦ ?_⟩
  have hqR_pos : (0 : ℝ) < q :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hq))
  have hqR_ne : (q : ℝ) ≠ 0 := hqR_pos.ne'
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos hqR_pos
  have hq2_ne : (q : ℝ) ^ 2 ≠ 0 := hq2_pos.ne'
  have hq_inv_lt : (1 : ℝ) / q < δ := by
    rw [div_lt_iff₀ hqR_pos]
    have h1 : 1 / δ < (q : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_left N 1).trans hq))
    rw [div_lt_iff₀ hδ, mul_comm] at h1; linarith
  let a (k : ℕ) : ℝ := (k : ℝ) / q
  have ha_le (k : ℕ) : a k ≤ a (k + 1) := by dsimp [a]; gcongr; exact Nat.le_succ k
  have ha_step (k : ℕ) : a (k + 1) - a k = (q : ℝ)⁻¹ := by
    dsimp [a]; push_cast; field_simp [hqR_ne]; ring
  have ha_mem (k : ℕ) (hk : k < q) (t : ℝ) (ht : t ∈ Icc (a k) (a (k + 1))) : t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hqR_pos.le) ht.1,
      le_trans ht.2 ((div_le_one hqR_pos).mpr (Nat.cast_le.mpr hk))⟩
  have hinner_cont (x : ℝ) : Continuous (fun y ↦ g (x, y)) :=
    hg_cont.comp (continuous_const.prodMk continuous_id)
  have houter_cont (c d : ℝ) : Continuous (fun x ↦ ∫ y in c..d, g (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont c d
  have hsplit_int : harmonicDensityInv ρ Ψ = ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
      ∫ x in (a i)..(a (i + 1)), ∫ y in (a j)..(a (j + 1)), g (x, y) := by
    have ha0 : a 0 = 0 := by simp [a]
    have haq : a q = 1 := div_self hqR_ne
    rw [← hg_int, ← ha0, ← haq, ← intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x ↦ ∫ y in (a 0)..(a q), g (x, y)) (a := a) (n := q) fun k _ ↦
        (houter_cont (a 0) (a q)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy_split (x : ℝ) : (∫ y in (a 0)..(a q), g (x, y)) =
        ∑ j ∈ Finset.range q, ∫ y in (a j)..(a (j + 1)), g (x, y) :=
      (intervalIntegral.sum_integral_adjacent_intervals (f := fun y ↦ g (x, y)) (a := a) (n := q)
        fun k _ ↦ (hinner_cont x).intervalIntegrable (a k) (a (k + 1))).symm
    simp_rw [hy_split]
    exact intervalIntegral.integral_finsetSum (s := Finset.range q) (μ := volume) fun j _ ↦
      (houter_cont (a j) (a (j + 1))).intervalIntegrable (a i) (a (i + 1))
  let rectErr (i j : ℕ) : ℝ := g (a i, a j) -
    (q : ℝ) ^ 2 * ∫ x in (a i)..(a (i + 1)), ∫ y in (a j)..(a (j + 1)), g (x, y)
  have hrect_bound : ∀ i ∈ Finset.range q, ∀ j ∈ Finset.range q, ‖rectErr i j‖ ≤ ε / 2 := by
    intro i hi j hj; rw [Finset.mem_range] at hi hj
    have hconst_rect : g (a i, a j) = (q : ℝ) ^ 2 *
        ∫ _ in (a i)..(a (i + 1)), ∫ _ in (a j)..(a (j + 1)), g (a i, a j) := by
      simp_rw [intervalIntegral.integral_const, smul_eq_mul, ha_step]; field_simp [hqR_ne]
    have hdiff : rectErr i j = (q : ℝ) ^ 2 *
        ∫ x in (a i)..(a (i + 1)), ∫ y in (a j)..(a (j + 1)), (g (a i, a j) - g (x, y)) := by
      dsimp [rectErr]; conv_lhs => rw [hconst_rect]
      rw [← mul_sub, ← intervalIntegral.integral_sub
        ((continuous_const (y := ∫ _ in (a j)..(a (j + 1)), g (a i, a j))).intervalIntegrable
          (a i) (a (i + 1)))
        ((houter_cont (a j) (a (j + 1))).intervalIntegrable (a i) (a (i + 1)))]
      congr 2; ext x
      rw [← intervalIntegral.integral_sub
        ((continuous_const (y := g (a i, a j))).intervalIntegrable (a j) (a (j + 1)))
        ((hinner_cont x).intervalIntegrable (a j) (a (j + 1)))]
    rw [hdiff, norm_mul, Real.norm_of_nonneg hq2_pos.le]
    have hpt_bound : ∀ x ∈ uIoc (a i) (a (i + 1)), ∀ y ∈ uIoc (a j) (a (j + 1)),
        ‖g (a i, a j) - g (x, y)‖ ≤ ε / 2 := by
      intro x hx y hy
      rw [uIoc_of_le (ha_le i)] at hx; rw [uIoc_of_le (ha_le j)] at hy
      have hdist : dist (a i, a j) (x, y) < δ := by
        rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, ?_⟩
        · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.le), neg_sub]
          calc x - a i ≤ a (i + 1) - a i := sub_le_sub_right hx.2 _
            _ = 1 / (q : ℝ) := by rw [ha_step i, one_div]
            _ < δ := hq_inv_lt
        · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.1.le), neg_sub]
          calc y - a j ≤ a (j + 1) - a j := sub_le_sub_right hy.2 _
            _ = 1 / (q : ℝ) := by rw [ha_step j, one_div]
            _ < δ := hq_inv_lt
      exact (hδ_bound (a i, a j) ⟨ha_mem i hi (a i) ⟨le_rfl, ha_le i⟩,
        ha_mem j hj (a j) ⟨le_rfl, ha_le j⟩⟩ (x, y)
        ⟨ha_mem i hi x ⟨hx.1.le, hx.2⟩, ha_mem j hj y ⟨hy.1.le, hy.2⟩⟩ hdist).le
    have hinner_norm : ∀ x ∈ uIoc (a i) (a (i + 1)),
        ‖∫ y in (a j)..(a (j + 1)), (g (a i, a j) - g (x, y))‖ ≤ (ε / 2) * (q : ℝ)⁻¹ :=
          fun x hx ↦ by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (hpt_bound x hx)
      rwa [ha_step j, abs_of_pos (inv_pos.mpr hqR_pos)] at h1
    have houter_norm :
        ‖∫ x in (a i)..(a (i + 1)), ∫ y in (a j)..(a (j + 1)), (g (a i, a j) - g (x, y))‖ ≤
          ((ε / 2) * (q : ℝ)⁻¹) * (q : ℝ)⁻¹ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hinner_norm
      rwa [ha_step i, abs_of_pos (inv_pos.mpr hqR_pos)] at h1
    calc (q : ℝ) ^ 2 *
          ‖∫ x in (a i)..(a (i + 1)), ∫ y in (a j)..(a (j + 1)), (g (a i, a j) - g (x, y))‖
        ≤ (q : ℝ) ^ 2 * (((ε / 2) * (q : ℝ)⁻¹) * (q : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left houter_norm hq2_pos.le
      _ = ε / 2 := by field_simp [hqR_ne]
  have havg_eq : harmonicDensitySampleAvg ρ Ψ θ₁₀ θ₂₀ q - harmonicDensityInv ρ Ψ =
      ((q : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, rectErr i j := by
    rw [hsplit_int]
    have hscale : ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
          ∫ x in (a i)..(a (i + 1)), ∫ y in (a j)..(a (j + 1)), g (x, y) =
        ((q : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q,
          ((q : ℝ) ^ 2 * ∫ x in (a i)..(a (i + 1)), ∫ y in (a j)..(a (j + 1)), g (x, y)) := by
      simp_rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hq2_ne, one_mul]
    rw [hscale]; dsimp [harmonicDensitySampleAvg, rectErr, g, a]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  rw [dist_eq_norm, havg_eq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hq2_pos.le)]
  have hsum_norm : ‖∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, rectErr i j‖ ≤
      (q : ℝ) ^ 2 * (ε / 2) := by
    calc ‖∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, rectErr i j‖
        ≤ ∑ i ∈ Finset.range q, ‖∑ j ∈ Finset.range q, rectErr i j‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, ‖rectErr i j‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range q, ∑ _ ∈ Finset.range q, (ε / 2) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hrect_bound i hi j hj
      _ = (q : ℝ) ^ 2 * (ε / 2) := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc ((q : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, rectErr i j‖
      ≤ ((q : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2 * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hq2_pos.le)
    _ = ε / 2 := inv_mul_cancel_left₀ hq2_ne _
    _ < ε := half_lt_self hε

end LatticeAverage

/-! ### Specializations to Theorems 3, 2, 1 and Periodic Theorem 3' -/

section Specializations

/-- **Theorem 3**: specializing the 3-form volume formula to volume-preserving symmetries
(`ρ = 1`) on `ALFoliatedSpace` yields `dV/dΨ = Δ₀(Ψ₁)`. -/
theorem hasDerivAt_enclosedVolume_thm3
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
    (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
    (Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
    (Δ₀ : ℝ → ℝ) (hΔ_surf : ∀ x : ALFoliatedSpace, Δ x = Δ₀ x.2)
    (h_ham : (fluxForm Ω B).interior u = alFluxForm)
    (hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1)
    (h_inv : ∀ x : ALFoliatedSpace,
      let V : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(u x).1 0, (B x).1 0; (u x).1 1, (B x).1 1]
      ∃ T : Matrix (Fin 2) (Fin 2) ℝ, V * T = 1 ∧ Matrix.det T = Δ x)
    (Ψ₀ Ψ₁ : ℝ) :
    HasDerivAt
      (fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
        (-alVolumeDensity Ω θ₁ θ₂ Ψ'))
      (Δ₀ Ψ₁) Ψ₁ := by
  let ρ1 : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯ := 1
  have hρ1 : ∀ x : ALFoliatedSpace, ρ1 x ≠ 0 := fun _ ↦ one_ne_zero
  have h_inv1 : ∀ x : ALFoliatedSpace,
      let V : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(u x).1 0, (ρ1 x)⁻¹ * (B x).1 0; (u x).1 1, (ρ1 x)⁻¹ * (B x).1 1]
      ∃ T : Matrix (Fin 2) (Fin 2) ℝ, V * T = 1 ∧ Matrix.det T = Δ x := by
    intro x
    simpa [ρ1] using h_inv x
  have h3p := hasDerivAt_enclosedVolume_thm3Prime_of_volumeForm Ω B u n ρ1 Δ hρ1
    h_ham hnΨ h_inv1 Δ₀ hΔ_surf Ψ₀ Ψ₁
  have hhd : harmonicDensity
      (fun θ₁ θ₂ Ψ' ↦ ρ1 ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
        else (θ₂ : AddCircle (1 : ℝ))), Ψ')) Ψ₁ = 1 := by
    rw [harmonicDensity_def, harmonicDensityInv_def]
    simp [ρ1]
  rwa [hhd, div_one] at h3p

/-- **Theorem 2**: for a volume-preserving symmetry on `ALFoliatedSpace` whose `(θ₁, θ₂)`
frequency matrix is inverse to `periodicOrbitLatticeMatrix (τ Ψ) (c Ψ) (T Ψ)`, the enclosed
volume satisfies `dV/dΨ = τ(Ψ₁) * T(Ψ₁)`. -/
theorem hasDerivAt_enclosedVolume_thm2
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
    (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
    (τ c T : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) (hT : ContDiff ℝ ∞ T)
    (h_ham : (fluxForm Ω B).interior u = alFluxForm)
    (hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1)
    (h_inv : ∀ x : ALFoliatedSpace,
      !![(u x).1 0, (B x).1 0; (u x).1 1, (B x).1 1] *
        periodicOrbitLatticeMatrix (τ x.2) (c x.2) (T x.2) = 1)
    (Ψ₀ Ψ₁ : ℝ) :
    HasDerivAt
      (fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
        (-alVolumeDensity Ω θ₁ θ₂ Ψ'))
      (τ Ψ₁ * T Ψ₁) Ψ₁ := by
  let Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯ :=
    ⟨fun x ↦ τ x.2 * T x.2, (hτ.mul hT).contMDiff.comp contMDiff_snd⟩
  have h_inv' : ∀ x : ALFoliatedSpace,
      let V : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(u x).1 0, (B x).1 0; (u x).1 1, (B x).1 1]
      ∃ M : Matrix (Fin 2) (Fin 2) ℝ, V * M = 1 ∧ Matrix.det M = Δ x := fun x ↦
    ⟨periodicOrbitLatticeMatrix (τ x.2) (c x.2) (T x.2), h_inv x,
      det_periodicOrbitLatticeMatrix (τ x.2) (c x.2) (T x.2)⟩
  exact hasDerivAt_enclosedVolume_thm3 Ω B u n Δ (fun Ψ ↦ τ Ψ * T Ψ) (fun _ ↦ rfl)
    h_ham hnΨ h_inv' Ψ₀ Ψ₁

/-- **Theorem 1**: quasisymmetric specialization of Theorem 2 with constant `u`-orbit period
`τ : ℝ`, yielding `dV/dΨ = τ * T(Ψ₁)`. -/
theorem hasDerivAt_enclosedVolume_thm1
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
    (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
    (τ : ℝ) (c T : ℝ → ℝ) (hT : ContDiff ℝ ∞ T)
    (h_ham : (fluxForm Ω B).interior u = alFluxForm)
    (hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1)
    (h_inv : ∀ x : ALFoliatedSpace,
      !![(u x).1 0, (B x).1 0; (u x).1 1, (B x).1 1] *
        periodicOrbitLatticeMatrix τ (c x.2) (T x.2) = 1)
    (Ψ₀ Ψ₁ : ℝ) :
    HasDerivAt
      (fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
        (-alVolumeDensity Ω θ₁ θ₂ Ψ'))
      (τ * T Ψ₁) Ψ₁ :=
  hasDerivAt_enclosedVolume_thm2 Ω B u n (fun _ ↦ τ) c T contDiff_const hT
    h_ham hnΨ h_inv Ψ₀ Ψ₁

/-- **Theorem 3' specialized to periodic orbits**: for a smooth nowhere-zero density `ρ` on
`ALFoliatedSpace` whose `(θ₁, θ₂)` frequency matrix for `(u, B/ρ)` is inverse to
`periodicOrbitLatticeMatrix (τ Ψ) (c Ψ) (T Ψ)`, the enclosed volume satisfies
`dV/dΨ = τ(Ψ₁) * T(Ψ₁) / ρ̂(Ψ₁)`. -/
theorem hasDerivAt_enclosedVolume_thm3Prime_periodic
    (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
    (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
    (ρ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
    (hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0)
    (τ c T : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) (hT : ContDiff ℝ ∞ T)
    (h_ham : (fluxForm Ω B).interior u = alFluxForm)
    (hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1)
    (h_inv : ∀ x : ALFoliatedSpace,
      !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1] *
        periodicOrbitLatticeMatrix (τ x.2) (c x.2) (T x.2) = 1)
    (Ψ₀ Ψ₁ : ℝ) :
    HasDerivAt
      (fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
        (-alVolumeDensity Ω θ₁ θ₂ Ψ'))
      (τ Ψ₁ * T Ψ₁ / harmonicDensity
        (fun θ₁ θ₂ Ψ' ↦ ρ ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
          else (θ₂ : AddCircle (1 : ℝ))), Ψ')) Ψ₁) Ψ₁ := by
  let Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯ :=
    ⟨fun x ↦ τ x.2 * T x.2, (hτ.mul hT).contMDiff.comp contMDiff_snd⟩
  have h_inv' : ∀ x : ALFoliatedSpace,
      let V : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1]
      ∃ M : Matrix (Fin 2) (Fin 2) ℝ, V * M = 1 ∧ Matrix.det M = Δ x := fun x ↦
    ⟨periodicOrbitLatticeMatrix (τ x.2) (c x.2) (T x.2), h_inv x,
      det_periodicOrbitLatticeMatrix (τ x.2) (c x.2) (T x.2)⟩
  exact hasDerivAt_enclosedVolume_thm3Prime_of_volumeForm Ω B u n ρ Δ hρ
    h_ham hnΨ h_inv' (fun Ψ ↦ τ Ψ * T Ψ) (fun _ ↦ rfl) Ψ₀ Ψ₁

end Specializations

/-! ### Intended-Domain Non-Vacuity Witness on `ALFoliatedSpace` -/

section NonVacuity

private instance instFactOnePosAL : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private noncomputable def circleCosLift (θ : AddCircle (1 : ℝ)) : ℝ :=
  Quotient.liftOn' θ (fun t : ℝ ↦ 2 + Real.cos (2 * Real.pi * t)) fun a b hab ↦ by
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨k, hk⟩ := hab
    simp only [zsmul_eq_mul, mul_one] at hk
    have hab_eq : b = a + (k : ℝ) := by linarith
    rw [hab_eq]
    have hper : 2 * Real.pi * (a + (k : ℝ)) = 2 * Real.pi * a + (k : ℤ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]

private theorem contMDiff_circleCosLift : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ circleCosLift := by
  have hcomp : circleCosLift ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) =
      fun t : ℝ ↦ 2 + Real.cos (2 * Real.pi * t) := rfl
  have hsmooth : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 + Real.cos (2 * Real.pi * t)) :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  exact ((AddCircle.isLocalDiffeomorph_coe 1 ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl).mp (by rw [hcomp]; exact hsmooth.contMDiff)

private theorem addCircle_coordChange_hasFDerivAt (a b : AddCircle (1 : ℝ))
    (ha : a ∈ (extChartAt 𝓘(ℝ) b).source) :
    HasFDerivAt (fun t : ℝ ↦ extChartAt 𝓘(ℝ) b ((extChartAt 𝓘(ℝ) a).symm t))
      (ContinuousLinearMap.id ℝ ℝ) (extChartAt 𝓘(ℝ) a a) := by
  have ha_chart : a ∈ (chartAt ℝ b).source := by rwa [← extChartAt_source 𝓘(ℝ)]
  obtain ⟨k, hk⟩ := AddCircle.exists_eventuallyEq_add_zsmul
    (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ a) hy)
    (fun y hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ b) hy)
    (mem_chart_source ℝ a) ha_chart
  set t₀ := extChartAt 𝓘(ℝ) a a
  have hleft : (extChartAt 𝓘(ℝ) a).symm t₀ = a :=
    (extChartAt 𝓘(ℝ) a).left_inv (mem_extChartAt_source a)
  have htend : Tendsto (extChartAt 𝓘(ℝ) a).symm (𝓝 t₀) (𝓝 a) := by
    have hc := (continuousAt_extChartAt_symm (I := 𝓘(ℝ)) a).tendsto
    rwa [hleft] at hc
  have h1 : (fun t ↦ chartAt ℝ b ((extChartAt 𝓘(ℝ) a).symm t)) =ᶠ[𝓝 t₀]
      fun t ↦ chartAt ℝ a ((extChartAt 𝓘(ℝ) a).symm t) + k • (1 : ℝ) :=
    hk.comp_tendsto htend
  have h2 : (fun t ↦ chartAt ℝ a ((extChartAt 𝓘(ℝ) a).symm t)) =ᶠ[𝓝 t₀] id := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ)) a).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℝ)) a)] with t ht
    exact (extChartAt 𝓘(ℝ) a).right_inv ht
  have h3 : (fun t : ℝ ↦ extChartAt 𝓘(ℝ) b ((extChartAt 𝓘(ℝ) a).symm t)) =ᶠ[𝓝 t₀]
      fun t ↦ t + k • (1 : ℝ) := by
    filter_upwards [h1, h2] with t ht1 ht2
    exact ht1.trans (congrArg (· + k • (1 : ℝ)) ht2)
  exact ((hasFDerivAt_id t₀).add_const (k • (1 : ℝ))).congr_of_eventuallyEq h3

private theorem alCoordChange_fderiv (x₀ x : ALFoliatedSpace)
    (hx : x ∈ (extChartAt alModelWithCorners x₀).source) :
    fderivWithin ℝ (fun w : ALModelTangent ↦
        extChartAt alModelWithCorners x₀ ((extChartAt alModelWithCorners x).symm w))
      (Set.range alModelWithCorners) (extChartAt alModelWithCorners x x) =
      ContinuousLinearMap.id ℝ ALModelTangent := by
  have hx_i (i : Fin 2) : x.1 i ∈ (extChartAt 𝓘(ℝ) (x₀.1 i)).source := by
    rw [extChartAt_prod, PartialEquiv.prod_source, TauCeti.extChartAt_pi,
      PartialEquiv.pi_source] at hx
    exact hx.1 i (Set.mem_univ i)
  let g : Fin 2 → ℝ → ℝ := fun i t ↦ extChartAt 𝓘(ℝ) (x₀.1 i) ((extChartAt 𝓘(ℝ) (x.1 i)).symm t)
  let t₀ : Fin 2 → ℝ := fun i ↦ extChartAt 𝓘(ℝ) (x.1 i) (x.1 i)
  have hg (i : Fin 2) : HasFDerivAt (g i) (ContinuousLinearMap.id ℝ ℝ) (t₀ i) :=
    addCircle_coordChange_hasFDerivAt (x.1 i) (x₀.1 i) (hx_i i)
  have hfst : HasFDerivAt (fun w : ALModelTangent ↦ fun i : Fin 2 ↦ g i (w.1 i))
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ) (t₀, x.2) := by
    refine (hasFDerivAt_pi.mpr fun i ↦ (hg i).comp (t₀, x.2)
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).hasFDerivAt).congr_fderiv ?_
    ext <;> simp
  have hΦ : HasFDerivAt (fun w : ALModelTangent ↦ (fun i : Fin 2 ↦ g i (w.1 i), w.2))
      (ContinuousLinearMap.id ℝ ALModelTangent) (t₀, x.2) :=
    hfst.prodMk (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).hasFDerivAt
  have hΦeq : (fun w : ALModelTangent ↦
      extChartAt alModelWithCorners x₀ ((extChartAt alModelWithCorners x).symm w)) =
      fun w : ALModelTangent ↦ (fun i : Fin 2 ↦ g i (w.1 i), w.2) := by
    funext w
    rw [extChartAt_prod, TauCeti.extChartAt_pi, extChartAt_model_space_eq_id]
    rfl
  have hz₀ : extChartAt alModelWithCorners x x = (t₀, x.2) := by
    rw [extChartAt_prod, TauCeti.extChartAt_pi, extChartAt_model_space_eq_id]
    rfl
  rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, hΦeq, hz₀, hΦ.fderiv]

private theorem contMDiff_alSection
    (s : ∀ x : ALFoliatedSpace, TangentSpace alModelWithCorners x)
    (hs : ContMDiff alModelWithCorners 𝓘(ℝ, ALModelTangent) ∞ (fun x ↦ (s x : ALModelTangent))) :
    ContMDiff alModelWithCorners (alModelWithCorners.prod 𝓘(ℝ, ALModelTangent)) ∞
      (fun x ↦ Bundle.TotalSpace.mk (F := ALModelTangent) x (s x)) := by
  intro x₀
  rw [Bundle.contMDiffAt_section_iff]
  have heq : (fun x ↦ (trivializationAt ALModelTangent (TangentSpace alModelWithCorners) x₀
      ⟨x, s x⟩).2) =ᶠ[𝓝 x₀] (fun x ↦ (s x : ALModelTangent)) := by
    filter_upwards [extChartAt_source_mem_nhds (I := alModelWithCorners) x₀] with x hx
    rw [TangentBundle.trivializationAt_apply]
    exact congrArg (fun L : ALModelTangent →L[ℝ] ALModelTangent ↦ L (s x : ALModelTangent))
      (alCoordChange_fderiv x₀ x hx)
  exact (hs x₀).congr_of_eventuallyEq heq

/-- **Intended-domain non-vacuity witness**: on `ALFoliatedSpace` with non-constant density
`ρ(θ₁, θ₂, Ψ) = 2 + cos(2π θ₁)`, constant lattice determinant `Δ = 1`, vector fields
`u = ∂_{θ₁}`, `B = ρ ∂_{θ₂}`, `n = ∂_Ψ`, and 3-form `Ω = -(1 * smoothInv ρ hρ) • dθ₁ ∧ dθ₂ ∧ dΨ`,
all hypotheses of `volumeForm_eq_det_div_density_wedge` and
`hasDerivAt_enclosedVolume_thm3Prime_of_volumeForm` hold jointly. -/
theorem nonvacuity_alVolumeFormula_example (Ψ₀ Ψ₁ : ℝ) :
    ∃ (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
      (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
        (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
      (ρ Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
      (_hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0),
      (∀ θ₁ θ₂ Ψ : ℝ,
        ρ ((fun i : Fin 2 ↦ if i = 0 then (θ₁ : AddCircle (1 : ℝ))
          else (θ₂ : AddCircle (1 : ℝ))), Ψ) = 2 + Real.cos (2 * Real.pi * θ₁)) ∧
      (fluxForm Ω B).interior u = alFluxForm ∧
      alFluxForm.interior n = SmoothForm.ofFunction 1 ∧
      (∀ x : ALFoliatedSpace,
        let V : Matrix (Fin 2) (Fin 2) ℝ :=
          !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1]
        ∃ T : Matrix (Fin 2) (Fin 2) ℝ, V * T = 1 ∧ Matrix.det T = Δ x) ∧
      HasDerivAt
        (fun Ψ ↦ ∫ Ψ' in Ψ₀..Ψ, ∫ θ₁ in (0 : ℝ)..1, ∫ θ₂ in (0 : ℝ)..1,
          (-alVolumeDensity Ω θ₁ θ₂ Ψ'))
        (1 / harmonicDensity (fun θ₁ _ _ ↦ 2 + Real.cos (2 * Real.pi * θ₁)) Ψ₁) Ψ₁ := by
  let ρ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯ :=
    ⟨fun x ↦ circleCosLift (x.1 0),
      contMDiff_circleCosLift.comp (contMDiff_apply.comp contMDiff_fst)⟩
  have hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0 := by
    intro x
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x.1 0)
    change circleCosLift (x.1 0) ≠ 0; rw [← ht]
    change 2 + Real.cos (2 * Real.pi * t) ≠ 0
    linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
  let u : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯ :=
    ⟨fun _ ↦ ((Pi.single 0 1 : Fin 2 → ℝ), 0), contMDiff_alSection _ contMDiff_const⟩
  let e₂ : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯ :=
    ⟨fun _ ↦ ((Pi.single 1 1 : Fin 2 → ℝ), 0), contMDiff_alSection _ contMDiff_const⟩
  let B : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯ := ρ • e₂
  let n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
      (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯ :=
    ⟨fun _ ↦ ((0 : Fin 2 → ℝ), 1), contMDiff_alSection _ contMDiff_const⟩
  let Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯ := 1
  let Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3 :=
    -(Δ * smoothInv ρ hρ) • alCoordVolumeForm
  have hB0 : ∀ x : ALFoliatedSpace, (B x).1 0 = 0 := fun x ↦ by
    rw [ContMDiffSection.smul_apply]
    change ρ x * (Pi.single 1 1 : Fin 2 → ℝ) 0 = 0
    simp
  have hB1 : ∀ x : ALFoliatedSpace, (B x).1 1 = ρ x := fun x ↦ by
    rw [ContMDiffSection.smul_apply]
    change ρ x * (Pi.single 1 1 : Fin 2 → ℝ) 1 = ρ x
    simp
  have hB2 : ∀ x : ALFoliatedSpace, (B x).2 = 0 := fun x ↦ by
    rw [ContMDiffSection.smul_apply]
    change ρ x * (0 : ℝ) = 0
    simp
  have hu0 : ∀ x : ALFoliatedSpace, (u x).1 0 = 1 := fun _ ↦ by
    change (Pi.single 0 1 : Fin 2 → ℝ) 0 = 1; simp
  have hu1 : ∀ x : ALFoliatedSpace, (u x).1 1 = 0 := fun _ ↦ by
    change (Pi.single 0 1 : Fin 2 → ℝ) 1 = 0; simp
  have hu2 : ∀ x : ALFoliatedSpace, (u x).2 = 0 := fun _ ↦ rfl
  have h_ham : (fluxForm Ω B).interior u = alFluxForm := by
    ext x w
    have hw : w = ![w 0] := by ext i; fin_cases i; rfl
    rw [SmoothForm.interior_apply, fluxForm_apply]
    have hvec : Matrix.vecCons (B x) (Matrix.vecCons (u x) w) = ![B x, u x, w 0] := by
      rw [hw]; ext i; fin_cases i <;> rfl
    rw [hvec, alFluxForm_apply]; dsimp [Ω, Δ]
    rw [SmoothForm.smul_contMDiffMap_apply, alCoordVolumeForm_def, wedge_one_one_one_apply]
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply, one_mul, smoothInv_apply, smul_eq_mul,
      alAngleForm_apply, alFluxForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, hB0 x, hB1 x, hB2 x, hu0 x, hu1 x, hu2 x]
    have hinv : (ρ x)⁻¹ * ρ x = 1 := inv_mul_cancel₀ (hρ x)
    linear_combination (w 0).2 * hinv
  have hnΨ : alFluxForm.interior n = SmoothForm.ofFunction 1 := by
    ext x v
    rw [SmoothForm.interior_apply, alFluxForm_apply, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply]
    rfl
  have h_inv : ∀ x : ALFoliatedSpace,
      let V : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1]
      ∃ T : Matrix (Fin 2) (Fin 2) ℝ, V * T = 1 ∧ Matrix.det T = Δ x := by
    intro x V; refine ⟨1, ?_, Matrix.det_one⟩
    have hV1 : V = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, hB0 x, hB1 x, hu0 x, hu1 x, inv_mul_cancel₀ (hρ x)]
    rw [hV1, one_mul]
  refine ⟨Ω, B, u, n, ρ, Δ, hρ, fun _ _ _ ↦ rfl, h_ham, hnΨ, h_inv, ?_⟩
  exact hasDerivAt_enclosedVolume_thm3Prime_of_volumeForm Ω B u n ρ Δ hρ h_ham hnΨ h_inv
    (fun _ ↦ 1) (fun _ ↦ rfl) Ψ₀ Ψ₁

/-- **Disproof of the literal `+`-signed volume-form identity under left interior contraction**:
with the standard convention `(ι_X α)(v) = α(X, v)`, the hypotheses `ι_u (ι_B Ω) = dΨ`,
`ι_n dΨ = 1`, and `𝒱(x) * 𝒯(x) = 1` force `Ω = -(Δ / ρ) • (dθ₁ ∧ dθ₂ ∧ dΨ)` rather than
`+(Δ / ρ) • (dθ₁ ∧ dθ₂ ∧ dΨ)`. -/
theorem not_volumeForm_eq_pos_det_div_density_wedge :
    ¬ ∀ (Ω : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3)
        (B u n : Cₛ^∞⟮alModelWithCorners; ALModelTangent,
          (TangentSpace alModelWithCorners : ALFoliatedSpace → Type _)⟯)
        (ρ Δ : C^∞⟮alModelWithCorners, ALFoliatedSpace; ℝ⟯)
        (hρ : ∀ x : ALFoliatedSpace, ρ x ≠ 0),
      (fluxForm Ω B).interior u = alFluxForm →
      alFluxForm.interior n = SmoothForm.ofFunction 1 →
      (∀ x : ALFoliatedSpace,
        let V : Matrix (Fin 2) (Fin 2) ℝ :=
          !![(u x).1 0, (ρ x)⁻¹ * (B x).1 0; (u x).1 1, (ρ x)⁻¹ * (B x).1 1]
        ∃ T : Matrix (Fin 2) (Fin 2) ℝ, V * T = 1 ∧ Matrix.det T = Δ x) →
      Ω = (Δ * smoothInv ρ hρ) • alCoordVolumeForm := by
  intro hall
  obtain ⟨Ω, B, u, n, ρ, Δ, hρ, _, h_ham, hnΨ, h_inv, _⟩ :=
    nonvacuity_alVolumeFormula_example 0 0
  have hpos := hall Ω B u n ρ Δ hρ h_ham hnΨ h_inv
  have hneg := volumeForm_eq_det_div_density_wedge Ω B u n ρ Δ hρ h_ham hnΨ h_inv
  have heq : -(Δ * smoothInv ρ hρ) • alCoordVolumeForm =
      (Δ * smoothInv ρ hρ) • alCoordVolumeForm := hneg.symm.trans hpos
  let x₀ : ALFoliatedSpace := ((0 : ALToroidalLeaf), (0 : ℝ))
  let w₀ : TangentSpace alModelWithCorners x₀ := ((Pi.single 0 1 : Fin 2 → ℝ), 0)
  let w₁ : TangentSpace alModelWithCorners x₀ := ((Pi.single 1 1 : Fin 2 → ℝ), 0)
  let w₂ : TangentSpace alModelWithCorners x₀ := ((0 : Fin 2 → ℝ), 1)
  have hval := congrArg (fun α : SmoothForm alModelWithCorners ALFoliatedSpace ℝ 3 ↦
    α.1 x₀ ![w₀, w₁, w₂]) heq
  rw [SmoothForm.smul_contMDiffMap_apply, SmoothForm.smul_contMDiffMap_apply,
    alCoordVolumeForm_apply_frame x₀ w₀ w₁ w₂ rfl rfl rfl] at hval
  simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.neg_apply, Pi.mul_apply,
    smoothInv_apply, smul_eq_mul, w₀, w₁, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, sub_zero] at hval
  obtain ⟨T, hVT, hdetT⟩ := h_inv x₀
  have hdet_prod : Matrix.det
      !![(u x₀).1 0, (ρ x₀)⁻¹ * (B x₀).1 0; (u x₀).1 1, (ρ x₀)⁻¹ * (B x₀).1 1] *
      Matrix.det T = 1 := by rw [← Matrix.det_mul, hVT, Matrix.det_one]
  have hΔ_ne : Δ x₀ ≠ 0 := by rw [← hdetT]; exact right_ne_zero_of_mul_eq_one hdet_prod
  have hprod_ne : Δ x₀ * (ρ x₀)⁻¹ ≠ 0 := mul_ne_zero hΔ_ne (inv_ne_zero (hρ x₀))
  exact hprod_ne (by linarith)

end NonVacuity

end Papers.arxiv_2510_01957
