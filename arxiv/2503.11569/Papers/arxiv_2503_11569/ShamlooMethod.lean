module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11569.DiscreteOps

/-!
# Existing SE-Sinc Collocation Method by Shamloo et al. (Basis and Linear System)

This module formalizes the single-exponential (`SE`) Sinc-collocation basis, approximate solution
`u_N^{SE}`, collocation matrices `\tilde{E}_n^{SE}`, `\tilde{V}_n^{SE}`, `\tilde{K}_n^{SE}`,
and equivalence with the nodal collocation system from Section 3.1 of Okayama
(`arXiv:2503.11569v3`). See `ShamlooSpace` and `ShamlooConvergence` for the $\mathbf{L}_\alpha$
space and Theorem 3.1 (`thm:Shamloo`), and `JohnOgbonnaMethod` for Section 3.2.

## Main declarations

* `Papers.arxiv_2503_11569.omegaLeftIcc`, `Papers.arxiv_2503_11569.omegaRightIcc`,
  `Papers.arxiv_2503_11569.sum_Icc_split_endpoints`.
* `Papers.arxiv_2503_11569.shamlooBasis`, `Papers.arxiv_2503_11569.shamlooSEApprox`,
  `Papers.arxiv_2503_11569.shamlooSEEMatrix`, `Papers.arxiv_2503_11569.shamlooSEVMatrix`,
  `Papers.arxiv_2503_11569.shamlooSEKMatrix`, `Papers.arxiv_2503_11569.shamlooSERHS`,
  `Papers.arxiv_2503_11569.shamlooSE_mulVec_apply`,
  `Papers.arxiv_2503_11569.shamlooSE_system_iff_collocation`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 1 (`\label{eq:uSEn}`, lines 217–230) and Section 3.1
  (`\label{eq:linear-eq-Shamloo}`, lines 595–706): `omegaLeftIcc`, `omegaRightIcc`,
  `shamlooBasis`, `shamlooSEApprox`, `shamlooSEEMatrix`, `shamlooSEVMatrix`, `shamlooSEKMatrix`,
  `shamlooSERHS`, `shamlooSE_system_iff_collocation`.

## Formalization notes

In `VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 3.1:
* In the displayed matrix $\tilde{E}_n^{\mathrm{SE}}$ (line 632), row $-N$, column $N$ prints
  $\omega_b(\psi^{\mathrm{SE}}(Nh))$ where evaluating $\omega_b$ at the row node
  $\psi^{\mathrm{SE}}(-Nh)$ yields $\omega_b(\psi^{\mathrm{SE}}(-Nh))$; `shamlooSEEMatrix` uses
  the row node consistently.
* In the interior columns of $\tilde{V}_n^{\mathrm{SE}}$ and $\tilde{K}_n^{\mathrm{SE}}$
  (lines 646, 665, 675, 694), the kernel subscripts are printed as $k$ rather than
  $k_1$ (Volterra) and $k_2$ (Fredholm); `shamlooSEVMatrix` and `shamlooSEKMatrix` use $k_1$ and
  $k_2$ consistently.
-/

public section

namespace Papers.arxiv_2503_11569

open Filter Set Topology
open scoped Matrix

/-! ### 1. Shamloo et al. Basis, Approximate Solution, and Collocation Matrices -/

/-- Left affine endpoint weight $\omega_a(t) = (b - t) / (b - a)$ on `C(Set.Icc a b, ℂ)`. -/
noncomputable def omegaLeftIcc (a b : ℝ) : C(Set.Icc a b, ℂ) :=
  ⟨fun t ↦ (((b - (t : ℝ)) / (b - a) : ℝ) : ℂ), by fun_prop⟩

/-- Definitional characterization of `omegaLeftIcc`. -/
theorem omegaLeftIcc_def (a b : ℝ) (t : Set.Icc a b) :
    omegaLeftIcc a b t = (((b - (t : ℝ)) / (b - a) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem omegaLeftIcc_apply (a b : ℝ) (t : Set.Icc a b) :
    omegaLeftIcc a b t = (((b - (t : ℝ)) / (b - a) : ℝ) : ℂ) := by rfl

/-- Right affine endpoint weight $\omega_b(t) = (t - a) / (b - a)$ on `C(Set.Icc a b, ℂ)`. -/
noncomputable def omegaRightIcc (a b : ℝ) : C(Set.Icc a b, ℂ) :=
  ⟨fun t ↦ ((((t : ℝ) - a) / (b - a) : ℝ) : ℂ), by fun_prop⟩

/-- Definitional characterization of `omegaRightIcc`. -/
theorem omegaRightIcc_def (a b : ℝ) (t : Set.Icc a b) :
    omegaRightIcc a b t = ((((t : ℝ) - a) / (b - a) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem omegaRightIcc_apply (a b : ℝ) (t : Set.Icc a b) :
    omegaRightIcc a b t = ((((t : ℝ) - a) / (b - a) : ℝ) : ℂ) := by rfl

/-- Left-endpoint value $\omega_a(a) = 1$. -/
@[grind =] theorem omegaLeftIcc_apply_left {a b : ℝ} (hab : a < b) :
    omegaLeftIcc a b ⟨a, le_rfl, hab.le⟩ = 1 := by
  simp [div_self (sub_pos.mpr hab).ne']

/-- Right-endpoint value $\omega_a(b) = 0$. -/
@[grind =] theorem omegaLeftIcc_apply_right {a b : ℝ} (hab : a < b) :
    omegaLeftIcc a b ⟨b, hab.le, le_rfl⟩ = 0 := by simp

/-- Left-endpoint value $\omega_b(a) = 0$. -/
@[grind =] theorem omegaRightIcc_apply_left {a b : ℝ} (hab : a < b) :
    omegaRightIcc a b ⟨a, le_rfl, hab.le⟩ = 0 := by simp

/-- Right-endpoint value $\omega_b(b) = 1$. -/
@[grind =] theorem omegaRightIcc_apply_right {a b : ℝ} (hab : a < b) :
    omegaRightIcc a b ⟨b, hab.le, le_rfl⟩ = 1 := by
  simp [div_self (sub_pos.mpr hab).ne']

/-- Shamloo et al. SE-Sinc basis on `[a, b]`: $\omega_a$ at $j = -N$, $\omega_b$ at $j = N$,
and $S(j, h) \circ (\psi^{\mathrm{SE}})^{-1}$ for $-N < j < N$. -/
noncomputable def shamlooBasis {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (j : Finset.Icc (-(N : ℤ)) N) : C(Set.Icc a b, ℂ) :=
  if (j : ℤ) = -(N : ℤ) then omegaLeftIcc a b
  else if (j : ℤ) = (N : ℤ) then omegaRightIcc a b
  else Sinc.genSincBasis ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
    (fun _ ht ↦ Sinc.seReal_seInv hab ht) (Sinc.seInv_seReal hab)
    (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh j

/-- Definitional expansion of `shamlooBasis`. -/
theorem shamlooBasis_def {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (j : Finset.Icc (-(N : ℤ)) N) :
    shamlooBasis hab N hh j =
      if (j : ℤ) = -(N : ℤ) then omegaLeftIcc a b
      else if (j : ℤ) = (N : ℤ) then omegaRightIcc a b
      else Sinc.genSincBasis ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
        (fun _ ht ↦ Sinc.seReal_seInv hab ht) (Sinc.seInv_seReal hab)
        (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh j := by rfl

@[simp, grind =] theorem shamlooBasis_apply_left {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (j : Finset.Icc (-(N : ℤ)) N) :
    shamlooBasis hab N hh j ⟨a, le_rfl, hab.le⟩ = if (j : ℤ) = -(N : ℤ) then 1 else 0 := by
  rw [shamlooBasis_def]
  split_ifs with hL hR
  · exact omegaLeftIcc_apply_left hab
  · exact omegaRightIcc_apply_left hab
  · rw [Sinc.genSincBasis_apply_left]
    have hne : j ≠ ⟨-(N : ℤ), by simp⟩ := fun h' ↦ hL (congrArg Subtype.val h')
    simp [hne]

@[simp, grind =] theorem shamlooBasis_apply_right {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {h : ℝ} (hh : 0 < h) (j : Finset.Icc (-(N : ℤ)) N) :
    shamlooBasis hab N hh j ⟨b, hab.le, le_rfl⟩ = if (j : ℤ) = (N : ℤ) then 1 else 0 := by
  rw [shamlooBasis_def]
  have hneN : -(N : ℤ) ≠ (N : ℤ) := by omega
  by_cases hL : (j : ℤ) = -(N : ℤ)
  · simp only [hL, ↓reduceIte, omegaLeftIcc_apply_right hab, hneN]
  · by_cases hR : (j : ℤ) = (N : ℤ)
    · simp only [hL, ↓reduceIte]; simp only [hR, ↓reduceIte, omegaRightIcc_apply_right hab]
    · simp only [hL, ↓reduceIte]; simp only [hR, ↓reduceIte]
      rw [Sinc.genSincBasis_apply_right]
      have hne : j ≠ ⟨(N : ℤ), by simp⟩ := fun h' ↦ hR (congrArg Subtype.val h')
      simp [hne]

/-- Interior evaluation of `shamlooBasis` on `(a, b)`. -/
theorem shamlooBasis_apply_Ioo {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (j : Finset.Icc (-(N : ℤ)) N) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    shamlooBasis hab N hh j ⟨t, ht.1.le, ht.2.le⟩ =
      if (j : ℤ) = -(N : ℤ) then (((b - t) / (b - a) : ℝ) : ℂ)
      else if (j : ℤ) = (N : ℤ) then (((t - a) / (b - a) : ℝ) : ℂ)
      else (Sinc.basis (j : ℤ) h (Sinc.seInv a b t) : ℂ) := by
  rw [shamlooBasis_def]
  split_ifs with hL hR
  · simp
  · simp
  · rw [Sinc.genSincBasis_apply_Ioo _ _ _ _ _ _ _ _ _ _ _ ht]
    simp [hL, hR]

@[simp, grind =] theorem shamlooBasis_apply_node {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    shamlooBasis hab N hh j (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) =
      if (j : ℤ) = -(N : ℤ) then
        (((b - Sinc.seReal a b ((i : ℤ) * h)) / (b - a) : ℝ) : ℂ)
      else if (j : ℤ) = (N : ℤ) then
        (((Sinc.seReal a b ((i : ℤ) * h) - a) / (b - a) : ℝ) : ℂ)
      else if i = j then 1 else 0 := by
  rw [shamlooBasis_def]
  by_cases hL : (j : ℤ) = -(N : ℤ)
  · simp only [hL, ↓reduceIte, omegaLeftIcc_apply, Sinc.genSincNode_val]
  · by_cases hR : (j : ℤ) = (N : ℤ)
    · simp only [hL, ↓reduceIte]
      simp only [hR, ↓reduceIte, omegaRightIcc_apply, Sinc.genSincNode_val]
    · simp only [hL, ↓reduceIte]; simp only [hR, ↓reduceIte]
      exact Sinc.genSincBasis_node ℂ hab (Sinc.continuous_seReal a b) (Sinc.seReal_mem_Ioo hab)
        (fun _ ht ↦ Sinc.seReal_seInv hab ht) (Sinc.seInv_seReal hab)
        (Sinc.tendsto_seInv_nhdsGT hab) (Sinc.tendsto_seInv_nhdsLT hab) N hh i j

/-- Shamloo et al. SE-Sinc approximate solution $u_N^{\mathrm{SE}}$ expanded in `shamlooBasis`. -/
noncomputable def shamlooSEApprox {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) : C(Set.Icc a b, ℂ) :=
  IntegralEquation.cardinalExpand (shamlooBasis hab N hh) c

/-- Definitional expansion of `shamlooSEApprox`. -/
theorem shamlooSEApprox_def {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ} (hh : 0 < h)
    (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    shamlooSEApprox hab N hh c = IntegralEquation.cardinalExpand (shamlooBasis hab N hh) c := by
  rfl

@[simp, grind =] theorem shamlooSEApprox_apply {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ) (t : Set.Icc a b) :
    shamlooSEApprox hab N hh c t =
      ∑ j : Finset.Icc (-(N : ℤ)) N, c j * shamlooBasis hab N hh j t := by
  rw [shamlooSEApprox_def, IntegralEquation.cardinalExpand_apply]

/-- Left-endpoint evaluation $u_N^{\mathrm{SE}}(a) = c_{-N}$. -/
@[grind =] theorem shamlooSEApprox_apply_left {a b : ℝ} (hab : a < b) (N : ℕ) {h : ℝ}
    (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    shamlooSEApprox hab N hh c ⟨a, le_rfl, hab.le⟩ = c ⟨-(N : ℤ), by simp⟩ := by
  rw [shamlooSEApprox_apply]
  have h1 : ∀ j : Finset.Icc (-(N : ℤ)) N,
      c j * shamlooBasis hab N hh j ⟨a, le_rfl, hab.le⟩ =
        if j = ⟨-(N : ℤ), by simp⟩ then c j else 0 := fun j ↦ by
    rw [shamlooBasis_apply_left]
    by_cases hj : j = ⟨-(N : ℤ), by simp⟩
    · subst hj; simp
    · have hj' : (j : ℤ) ≠ -(N : ℤ) := fun h' ↦ hj (Subtype.ext h')
      simp [hj, hj']
  simp_rw [h1]; simp

/-- Right-endpoint evaluation $u_N^{\mathrm{SE}}(b) = c_N$ for `1 ≤ N`. -/
@[grind =] theorem shamlooSEApprox_apply_right {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {h : ℝ} (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    shamlooSEApprox hab N hh c ⟨b, hab.le, le_rfl⟩ = c ⟨(N : ℤ), by simp⟩ := by
  rw [shamlooSEApprox_apply]
  have h1 : ∀ j : Finset.Icc (-(N : ℤ)) N,
      c j * shamlooBasis hab N hh j ⟨b, hab.le, le_rfl⟩ =
        if j = ⟨(N : ℤ), by simp⟩ then c j else 0 := fun j ↦ by
    rw [shamlooBasis_apply_right hab hN]
    by_cases hj : j = ⟨(N : ℤ), by simp⟩
    · subst hj; simp
    · have hj' : (j : ℤ) ≠ (N : ℤ) := fun h' ↦ hj (Subtype.ext h')
      simp [hj, hj']
  simp_rw [h1]; simp

/-- Split a finite sum over `Finset.Icc (-N : ℤ) N` into the `-N` term, the interior `-N+1..N-1`
sum, and the `N` term (for `1 ≤ N`). -/
theorem sum_Icc_split_endpoints {α : Type*} [AddCommMonoid α] {N : ℕ} (hN : 1 ≤ N)
    (f : Finset.Icc (-(N : ℤ)) N → α) :
    ∑ j : Finset.Icc (-(N : ℤ)) N, f j =
      f ⟨-(N : ℤ), by simp⟩ +
        (∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
          f ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
            by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩) +
        f ⟨(N : ℤ), by simp⟩ := by
  let jL : Finset.Icc (-(N : ℤ)) N := ⟨-(N : ℤ), by simp⟩
  let jR : Finset.Icc (-(N : ℤ)) N := ⟨(N : ℤ), by simp⟩
  have hLR : jL ≠ jR := fun h ↦ by
    have := congrArg Subtype.val h; dsimp [jL, jR] at this; omega
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Finset.Icc (-(N : ℤ)) N)) f
    (Finset.mem_univ jL)
  have hRmem : jR ∈ Finset.univ.erase jL := Finset.mem_erase.mpr ⟨hLR.symm, Finset.mem_univ jR⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase jL) f hRmem
  rw [← h1, ← h2]
  have hbij : ∑ j ∈ (Finset.univ.erase jL).erase jR, f j =
      ∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
        f ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
          by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ := by
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, ?_⟩) ?_ ?_ ?_ ?_
    · have hjR : j ≠ jR := (Finset.mem_erase.mp hj).1
      have hjL : j ≠ jL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hjv := Finset.mem_Icc.mp j.2
      have hneL : (j : ℤ) ≠ -(N : ℤ) := fun h ↦ hjL (Subtype.ext h)
      have hneR : (j : ℤ) ≠ (N : ℤ) := fun h ↦ hjR (Subtype.ext h)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj; exact Finset.mem_attach _ _
    · intro a _ b _ hab; exact Subtype.ext (Subtype.mk.inj hab)
    · intro b _
      let a : Finset.Icc (-(N : ℤ)) N :=
        ⟨b.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp b.2).1],
          by linarith [(Finset.mem_Icc.mp b.2).2]⟩⟩
      refine ⟨a, ?_, Subtype.ext rfl⟩
      have hb := Finset.mem_Icc.mp b.2
      exact Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Subtype.val h; dsimp [a, jR] at this; omega,
        Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Subtype.val h; dsimp [a, jL] at this; omega, Finset.mem_univ a⟩⟩
    · intro j _; rfl
  rw [hbij]; abel

/-- Interior expansion of `shamlooSEApprox` on `(a, b)` matching the endpoint-augmented Sinc
formula. -/
theorem shamlooSEApprox_apply_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {h : ℝ}
    (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    shamlooSEApprox hab N hh c ⟨t, ht.1.le, ht.2.le⟩ =
      c ⟨-(N : ℤ), by simp⟩ * (((b - t) / (b - a) : ℝ) : ℂ) +
        (∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
          c ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
            by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ *
            (Sinc.basis j.1 h (Sinc.seInv a b t) : ℂ)) +
        c ⟨(N : ℤ), by simp⟩ * (((t - a) / (b - a) : ℝ) : ℂ) := by
  rw [shamlooSEApprox_apply, sum_Icc_split_endpoints hN]
  have hneN : -(N : ℤ) ≠ (N : ℤ) := by omega
  congr 1
  · congr 1
    · rw [shamlooBasis_apply_Ioo hab N hh _ ht]; simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [shamlooBasis_apply_Ioo hab N hh _ ht]
      have hj := Finset.mem_Icc.mp j.2
      have hL : (j.1 : ℤ) ≠ -(N : ℤ) := by omega
      have hR : (j.1 : ℤ) ≠ (N : ℤ) := by omega
      simp [hL, hR]
  · rw [shamlooBasis_apply_Ioo hab N hh _ ht]; simp [hneN.symm]

/-- Evaluation of `shamlooSEApprox` at the SE collocation node `SE(i h)`. -/
theorem shamlooSEApprox_apply_node {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {h : ℝ}
    (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ) (i : Finset.Icc (-(N : ℤ)) N) :
    shamlooSEApprox hab N hh c (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) =
      c ⟨-(N : ℤ), by simp⟩ *
          (((b - Sinc.seReal a b ((i : ℤ) * h)) / (b - a) : ℝ) : ℂ) +
        (if (i : ℤ) = -(N : ℤ) ∨ (i : ℤ) = (N : ℤ) then 0 else c i) +
        c ⟨(N : ℤ), by simp⟩ *
          (((Sinc.seReal a b ((i : ℤ) * h) - a) / (b - a) : ℝ) : ℂ) := by
  rw [shamlooSEApprox_apply, sum_Icc_split_endpoints hN]
  have hneN : -(N : ℤ) ≠ (N : ℤ) := by omega
  congr 1
  · congr 1
    · rw [shamlooBasis_apply_node]; simp
    · have hterm : ∀ j : {x // x ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)},
          c ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
            by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ *
            shamlooBasis hab N hh ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
              by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩
              (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) =
          if (j.1 : ℤ) = (i : ℤ) then c i else 0 := fun j ↦ by
        rw [shamlooBasis_apply_node]
        have hj := Finset.mem_Icc.mp j.2
        have hL : (j.1 : ℤ) ≠ -(N : ℤ) := by omega
        have hR : (j.1 : ℤ) ≠ (N : ℤ) := by omega
        simp only [hL, hR, ↓reduceIte]
        by_cases hji : j.1 = (i : ℤ)
        · have heq : i = ⟨j.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ := Subtype.ext hji.symm
          simp only [← heq, ↓reduceIte, mul_one]; simp [hji]
        · have hne : i ≠ ⟨j.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ :=
            fun h' ↦ hji (congrArg Subtype.val h').symm
          simp [hne, hji]
      simp_rw [hterm]
      by_cases hi : (i : ℤ) = -(N : ℤ) ∨ (i : ℤ) = (N : ℤ)
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj := Finset.mem_Icc.mp j.2
        have hne : j.1 ≠ (i : ℤ) := by rcases hi with h1 | h2 <;> omega
        simp [hne]
      · simp only [hi, ↓reduceIte]
        push Not at hi
        have him : (i : ℤ) ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
          have hiv := Finset.mem_Icc.mp i.2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single ⟨(i : ℤ), him⟩]
        · simp
        · intro j _ hne
          have hne' : j.1 ≠ (i : ℤ) := fun h' ↦ hne (Subtype.ext h')
          simp [hne']
        · intro hmem; exact (hmem (Finset.mem_attach _ _)).elim
  · rw [shamlooBasis_apply_node]; simp [hneN.symm]

/-- Shamloo et al. collocation matrix $\tilde{E}_n^{\mathrm{SE}}$ whose `(i, j)` entry is
`shamlooBasis j` evaluated at the node `SE(i h)`. -/
noncomputable def shamlooSEEMatrix (a b : ℝ) (N : ℕ) (h : ℝ) :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  Matrix.of fun i j ↦
    if (j : ℤ) = -(N : ℤ) then
      (((b - Sinc.seReal a b ((i : ℤ) * h)) / (b - a) : ℝ) : ℂ)
    else if (j : ℤ) = (N : ℤ) then
      (((Sinc.seReal a b ((i : ℤ) * h) - a) / (b - a) : ℝ) : ℂ)
    else if i = j then 1 else 0

/-- Definitional entry formula for `shamlooSEEMatrix`. -/
theorem shamlooSEEMatrix_def (a b : ℝ) (N : ℕ) (h : ℝ) (i j : Finset.Icc (-(N : ℤ)) N) :
    shamlooSEEMatrix a b N h i j =
      if (j : ℤ) = -(N : ℤ) then
        (((b - Sinc.seReal a b ((i : ℤ) * h)) / (b - a) : ℝ) : ℂ)
      else if (j : ℤ) = (N : ℤ) then
        (((Sinc.seReal a b ((i : ℤ) * h) - a) / (b - a) : ℝ) : ℂ)
      else if i = j then 1 else 0 := by unfold shamlooSEEMatrix; rfl

@[simp, grind =] theorem shamlooSEEMatrix_apply (a b : ℝ) (N : ℕ) (h : ℝ)
    (i j : Finset.Icc (-(N : ℤ)) N) :
    shamlooSEEMatrix a b N h i j =
      if (j : ℤ) = -(N : ℤ) then
        (((b - Sinc.seReal a b ((i : ℤ) * h)) / (b - a) : ℝ) : ℂ)
      else if (j : ℤ) = (N : ℤ) then
        (((Sinc.seReal a b ((i : ℤ) * h) - a) / (b - a) : ℝ) : ℂ)
      else if i = j then 1 else 0 :=
  shamlooSEEMatrix_def a b N h i j

/-- Shamloo et al. Volterra collocation matrix $\tilde{V}_n^{\mathrm{SE}}$. -/
noncomputable def shamlooSEVMatrix {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  Matrix.of fun i j ↦
    volterraSECLM hab k₁ hk₁ N hh (shamlooBasis hab N hh j)
      (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)

/-- Definitional entry formula for `shamlooSEVMatrix`. -/
theorem shamlooSEVMatrix_def {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    shamlooSEVMatrix hab k₁ hk₁ N hh i j =
      volterraSECLM hab k₁ hk₁ N hh (shamlooBasis hab N hh j)
        (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) := by unfold shamlooSEVMatrix; rfl

@[simp, grind =] theorem shamlooSEVMatrix_apply {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    shamlooSEVMatrix hab k₁ hk₁ N hh i j =
      volterraSECLM hab k₁ hk₁ N hh (shamlooBasis hab N hh j)
        (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) :=
  shamlooSEVMatrix_def hab k₁ hk₁ N hh i j

/-- Explicit column-wise entry formula for `shamlooSEVMatrix`: endpoint columns apply
`volterraSECLM` to $\omega_a$ and $\omega_b$, while interior columns reduce to
`volterraSEMatrix`. -/
theorem shamlooSEVMatrix_entry {a b : ℝ} (hab : a < b) (k₁ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    shamlooSEVMatrix hab k₁ hk₁ N hh i j =
      if (j : ℤ) = -(N : ℤ) then
        volterraSECLM hab k₁ hk₁ N hh (omegaLeftIcc a b)
          (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)
      else if (j : ℤ) = (N : ℤ) then
        volterraSECLM hab k₁ hk₁ N hh (omegaRightIcc a b)
          (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)
      else volterraSEMatrix a b k₁ N h i j := by
  rw [shamlooSEVMatrix_apply]
  split_ifs with hL hR
  · rw [shamlooBasis_def]; simp only [hL, ↓reduceIte]
  · rw [shamlooBasis_def]; simp only [hL, ↓reduceIte]; simp only [hR, ↓reduceIte]
  · rw [volterraSECLM_apply, discreteVolterraCLM_apply_node, volterraSEMatrix_apply]
    have hterm : ∀ r : Finset.Icc (-(N : ℤ)) N,
        k₁ (Sinc.seReal a b ((i : ℤ) * h)) (Sinc.seReal a b ((r : ℤ) * h)) *
          shamlooBasis hab N hh j (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h r) *
          (Sinc.seDeriv a b ((r : ℤ) * h) : ℂ) *
          (Sinc.indefBasis (r : ℤ) h ((i : ℤ) * h) : ℂ) =
        if r = j then
          k₁ (Sinc.seReal a b ((i : ℤ) * h)) (Sinc.seReal a b ((j : ℤ) * h)) *
            (Sinc.seDeriv a b ((j : ℤ) * h) : ℂ) *
            (Sinc.indefBasis (j : ℤ) h ((i : ℤ) * h) : ℂ)
        else 0 := fun r ↦ by
      rw [shamlooBasis_apply_node]
      simp only [hL, hR, ↓reduceIte]
      split_ifs with hrj
      · subst hrj; ring
      · simp
    simp_rw [hterm]; simp

/-- Shamloo et al. Fredholm collocation matrix $\tilde{K}_n^{\mathrm{SE}}$. -/
noncomputable def shamlooSEKMatrix {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) :
    Matrix (Finset.Icc (-(N : ℤ)) N) (Finset.Icc (-(N : ℤ)) N) ℂ :=
  Matrix.of fun i j ↦
    fredholmSECLM hab k₂ hk₂ N h (shamlooBasis hab N hh j)
      (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)

/-- Definitional entry formula for `shamlooSEKMatrix`. -/
theorem shamlooSEKMatrix_def {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    shamlooSEKMatrix hab k₂ hk₂ N hh i j =
      fredholmSECLM hab k₂ hk₂ N h (shamlooBasis hab N hh j)
        (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) := by unfold shamlooSEKMatrix; rfl

@[simp, grind =] theorem shamlooSEKMatrix_apply {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    shamlooSEKMatrix hab k₂ hk₂ N hh i j =
      fredholmSECLM hab k₂ hk₂ N h (shamlooBasis hab N hh j)
        (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) :=
  shamlooSEKMatrix_def hab k₂ hk₂ N hh i j

/-- Explicit column-wise entry formula for `shamlooSEKMatrix`: endpoint columns apply
`fredholmSECLM` to $\omega_a$ and $\omega_b$, while interior columns reduce to
`fredholmSEMatrix`. -/
theorem shamlooSEKMatrix_entry {a b : ℝ} (hab : a < b) (k₂ : ℂ → ℂ → ℂ)
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (i j : Finset.Icc (-(N : ℤ)) N) :
    shamlooSEKMatrix hab k₂ hk₂ N hh i j =
      if (j : ℤ) = -(N : ℤ) then
        fredholmSECLM hab k₂ hk₂ N h (omegaLeftIcc a b)
          (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)
      else if (j : ℤ) = (N : ℤ) then
        fredholmSECLM hab k₂ hk₂ N h (omegaRightIcc a b)
          (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)
      else fredholmSEMatrix a b k₂ N h i j := by
  rw [shamlooSEKMatrix_apply]
  split_ifs with hL hR
  · rw [shamlooBasis_def]; simp only [hL, ↓reduceIte]
  · rw [shamlooBasis_def]; simp only [hL, ↓reduceIte]; simp only [hR, ↓reduceIte]
  · rw [fredholmSECLM_apply, fredholmSEMatrix_apply]
    have hterm : ∀ r : Finset.Icc (-(N : ℤ)) N,
        k₂ (Sinc.seReal a b ((i : ℤ) * h)) (Sinc.seReal a b ((r : ℤ) * h)) *
          shamlooBasis hab N hh j (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h r) *
          (Sinc.seDeriv a b ((r : ℤ) * h) : ℂ) =
        if r = j then
          k₂ (Sinc.seReal a b ((i : ℤ) * h)) (Sinc.seReal a b ((j : ℤ) * h)) *
            (Sinc.seDeriv a b ((j : ℤ) * h) : ℂ)
        else 0 := fun r ↦ by
      rw [shamlooBasis_apply_node]
      simp only [hL, hR, ↓reduceIte]
      split_ifs with hrj
      · subst hrj; ring
      · simp
    simp only [Sinc.genSincNode_val]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- Right-hand side nodal vector $\mathbf{g}_n^{\mathrm{SE}}$ for the Shamloo et al. system. -/
noncomputable def shamlooSERHS {a b : ℝ} (hab : a < b) (g : C(Set.Icc a b, ℂ)) (N : ℕ) (h : ℝ) :
    Finset.Icc (-(N : ℤ)) N → ℂ :=
  fun i ↦ g (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i)

/-- Definitional entry formula for `shamlooSERHS`. -/
theorem shamlooSERHS_def {a b : ℝ} (hab : a < b) (g : C(Set.Icc a b, ℂ)) (N : ℕ) (h : ℝ)
    (i : Finset.Icc (-(N : ℤ)) N) :
    shamlooSERHS hab g N h i = g (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) := by rfl

@[simp, grind =] theorem shamlooSERHS_apply {a b : ℝ} (hab : a < b) (g : C(Set.Icc a b, ℂ))
    (N : ℕ) (h : ℝ) (i : Finset.Icc (-(N : ℤ)) N) :
    shamlooSERHS hab g N h i = g (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) := by rfl

/-- Action of the Shamloo et al. system matrix on a coefficient vector `c` equals nodal
evaluation of the collocation operator applied to `shamlooSEApprox c`. -/
theorem shamlooSE_mulVec_apply {a b : ℝ} (hab : a < b) (k₁ k₂ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ)
    (i : Finset.Icc (-(N : ℤ)) N) :
    ((shamlooSEEMatrix a b N h - shamlooSEVMatrix hab k₁ hk₁ N hh -
        shamlooSEKMatrix hab k₂ hk₂ N hh) *ᵥ c) i =
      (shamlooSEApprox hab N hh c -
        volterraSECLM hab k₁ hk₁ N hh (shamlooSEApprox hab N hh c) -
        fredholmSECLM hab k₂ hk₂ N h (shamlooSEApprox hab N hh c))
        (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) := by
  have hexp : shamlooSEApprox hab N hh c =
      ∑ j : Finset.Icc (-(N : ℤ)) N, c j • shamlooBasis hab N hh j := by
    rw [shamlooSEApprox_def, IntegralEquation.cardinalExpand_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
    shamlooSEEMatrix_apply, shamlooSEVMatrix_apply, shamlooSEKMatrix_apply,
    ContinuousMap.sub_apply, hexp, map_sum, map_smul, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, shamlooBasis_apply_node]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Equivalence between the Shamloo et al. linear system and nodal collocation of
$u_N^{\mathrm{SE}} - \mathcal{V}_N^{\mathrm{SE}} u_N^{\mathrm{SE}} -
\mathcal{K}_N^{\mathrm{SE}} u_N^{\mathrm{SE}} = g$. -/
theorem shamlooSE_system_iff_collocation {a b : ℝ} (hab : a < b) (k₁ k₂ : ℂ → ℂ → ℂ)
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (g : C(Set.Icc a b, ℂ)) (N : ℕ) {h : ℝ} (hh : 0 < h) (c : Finset.Icc (-(N : ℤ)) N → ℂ) :
    (shamlooSEEMatrix a b N h - shamlooSEVMatrix hab k₁ hk₁ N hh -
        shamlooSEKMatrix hab k₂ hk₂ N hh) *ᵥ c = shamlooSERHS hab g N h ↔
      ∀ i : Finset.Icc (-(N : ℤ)) N,
        (shamlooSEApprox hab N hh c -
          volterraSECLM hab k₁ hk₁ N hh (shamlooSEApprox hab N hh c) -
          fredholmSECLM hab k₂ hk₂ N h (shamlooSEApprox hab N hh c))
          (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) =
        g (Sinc.genSincNode (Sinc.seReal_mem_Ioo hab) N h i) := by
  rw [funext_iff]
  exact forall_congr' fun i ↦ by rw [shamlooSE_mulVec_apply, shamlooSERHS_apply]

end Papers.arxiv_2503_11569
