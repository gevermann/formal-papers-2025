module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2504_03427.GraphHodge

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Discrete Hodge Decomposition and Graph Laplacian Specializations

This module establishes the discrete Hodge decomposition, mutual orthogonality of exact, coexact,
and harmonic discrete forms, the discrete Hodge cohomology isomorphism, the decomposition and
up/down duality of nonzero eigenspaces, and the specializations and $0$-th Betti number of the
$0$-th Hodge Laplacian from Section 2 of `arXiv:2504.03427v2`.

## Main declarations

- `ker_fullHodgeLaplacian`, `discreteInner_coboundaryAdj_coboundary_eq_zero`,
  `discreteInner_coboundaryAdj_ker_eq_zero`, `discreteInner_ker_coboundary_eq_zero`,
  `range_fullHodgeLaplacian`, `hodge_decomposition_unique`.
- `range_coboundary_le_ker_coboundary`, `DiscreteCohomology`, `discreteCohomologyEquiv`,
  `finrank_discreteCohomology_eq`.
- `coboundaryAdj_coboundaryAdj`, `downHodgeLaplacian_comp_upHodgeLaplacian`,
  `upHodgeLaplacian_comp_downHodgeLaplacian`, `disjoint_eigenspace_up_down`,
  `eigenspace_fullHodgeLaplacian_eq_sup`, `finrank_eigenspace_fullHodgeLaplacian`,
  `eigenspaceDownEquivUp`, `finrank_eigenspace_downHodgeLaplacian_eq_upHodgeLaplacian`.
- `coboundary_ofZeroForm_apply`, `upHodgeLaplacian_unnormalized_zeroForm`,
  `upHodgeLaplacian_randomWalk_zeroForm`, `ker_upHodgeLaplacian_zeroForm`,
  `finrank_ker_upHodgeLaplacian_zeroForm_eq_one`.

## Source correspondence

- Section 2 (`\label{section:HodgeLaplacian}`): Example 1 (unnormalized and random-walk graph
  Laplacians and connected $0$-th Betti number), discrete Hodge decomposition, discrete
  cohomology isomorphism, and nonzero eigenspace decomposition and up/down duality.
-/

public section

namespace Papers.arxiv_2504_03427

open Finset

/-- Kernel characterization for the full Hodge Laplacian:
`\ker(\mathscr{L}_{\ell+1}) = \ker(\delta_{\ell+1}) \cap \ker(\delta_\ell^*)`. -/
theorem ker_fullHodgeLaplacian {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx) (hk'_pos : ∀ idx, 0 < k' idx) :
    LinearMap.ker (fullHodgeLaplacian kPrev k k' hkPrev hk hk') =
      LinearMap.ker (coboundary (n := n) (ℓ := ℓ + 1)) ⊓
        LinearMap.ker (coboundaryAdj kPrev k hkPrev hk) := by
  ext ω; simp only [LinearMap.mem_ker, Submodule.mem_inf]
  constructor
  · intro h
    have h0 : discreteInner k ω (fullHodgeLaplacian kPrev k k' hkPrev hk hk' ω) = 0 := by
      rw [h, discreteInner_zero_right]
    rw [fullHodgeLaplacian_apply, discreteInner_add_right,
      discreteInner_upHodgeLaplacian_right hk hk' hk_pos,
      discreteInner_downHodgeLaplacian_right hkPrev hk hkPrev_pos] at h0
    have h1 := discreteInner_self_nonneg (fun idx ↦ (hk'_pos idx).le) (coboundary ω)
    have h2 := discreteInner_self_nonneg (fun idx ↦ (hkPrev_pos idx).le)
      (coboundaryAdj kPrev k hkPrev hk ω)
    exact ⟨(discreteInner_self_eq_zero_iff hk'_pos _).mp (by linarith),
      (discreteInner_self_eq_zero_iff hkPrev_pos _).mp (by linarith)⟩
  · rintro ⟨h1, h2⟩
    simp [fullHodgeLaplacian_apply, upHodgeLaplacian_apply, downHodgeLaplacian_apply, h1, h2]

/-- Mutual orthogonality of `\mathrm{im}(\delta_{\ell+1}^*)` and `\mathrm{im}(\delta_\ell)`. -/
theorem discreteInner_coboundaryAdj_coboundary_eq_zero {n ℓ : ℕ}
    {k : (Fin (ℓ + 2) → Fin n) → ℝ} {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k') (hk_pos : ∀ idx, 0 < k idx)
    (α : DiscreteForm n (ℓ + 2)) (β : DiscreteForm n ℓ) :
    discreteInner k (coboundaryAdj k k' hk hk' α) (coboundary β) = 0 := by
  rw [discreteInner_coboundaryAdj_left hk hk' hk_pos, coboundary_coboundary,
    discreteInner_zero_right]

/-- Mutual orthogonality of `\mathrm{im}(\delta_{\ell+1}^*)` and `\ker(\mathscr{L}_{\ell+1})`. -/
theorem discreteInner_coboundaryAdj_ker_eq_zero {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx) (hk'_pos : ∀ idx, 0 < k' idx)
    (α : DiscreteForm n (ℓ + 2)) {h : DiscreteForm n (ℓ + 1)}
    (hh : h ∈ LinearMap.ker (fullHodgeLaplacian kPrev k k' hkPrev hk hk')) :
    discreteInner k (coboundaryAdj k k' hk hk' α) h = 0 := by
  rw [ker_fullHodgeLaplacian hkPrev hk hk' hkPrev_pos hk_pos hk'_pos] at hh
  rw [discreteInner_coboundaryAdj_left hk hk' hk_pos, LinearMap.mem_ker.mp hh.1,
    discreteInner_zero_right]

/-- Mutual orthogonality of `\ker(\mathscr{L}_{\ell+1})` and `\mathrm{im}(\delta_\ell)`. -/
theorem discreteInner_ker_coboundary_eq_zero {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx) (hk'_pos : ∀ idx, 0 < k' idx)
    {h : DiscreteForm n (ℓ + 1)}
    (hh : h ∈ LinearMap.ker (fullHodgeLaplacian kPrev k k' hkPrev hk hk'))
    (β : DiscreteForm n ℓ) :
    discreteInner k h (coboundary β) = 0 := by
  rw [ker_fullHodgeLaplacian hkPrev hk hk' hkPrev_pos hk_pos hk'_pos] at hh
  rw [← discreteInner_coboundaryAdj_left hkPrev hk hkPrev_pos, LinearMap.mem_ker.mp hh.2,
    discreteInner_zero_left]

/-- Image of the full Hodge Laplacian equals `\mathrm{im}(\delta_{\ell+1}^*) \sqcup
\mathrm{im}(\delta_\ell)` and is complementary to `\ker(\mathscr{L}_{\ell+1})`. -/
theorem range_fullHodgeLaplacian {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx) (hk'_pos : ∀ idx, 0 < k' idx) :
    LinearMap.range (fullHodgeLaplacian kPrev k k' hkPrev hk hk') =
      LinearMap.range (coboundaryAdj k k' hk hk') ⊔
        LinearMap.range (coboundary (n := n) (ℓ := ℓ)) := by
  let L := fullHodgeLaplacian kPrev k k' hkPrev hk hk'
  let S : Submodule ℝ (DiscreteForm n (ℓ + 1)) :=
    LinearMap.range (coboundaryAdj k k' hk hk') ⊔ LinearMap.range (coboundary (n := n) (ℓ := ℓ))
  have hle : LinearMap.range L ≤ S := by
    rintro _ ⟨ω, rfl⟩
    dsimp only [L]
    rw [fullHodgeLaplacian_apply, upHodgeLaplacian_apply, downHodgeLaplacian_apply]
    exact Submodule.add_mem_sup
      (LinearMap.mem_range_self (coboundaryAdj k k' hk hk') (coboundary ω))
      (LinearMap.mem_range_self (coboundary (n := n) (ℓ := ℓ))
        (coboundaryAdj kPrev k hkPrev hk ω))
  have hdisj' : Disjoint (LinearMap.ker L) S := by
    rw [Submodule.disjoint_def]; intro x hxker hxsup
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hxsup
    obtain ⟨α, rfl⟩ := hu; obtain ⟨β, rfl⟩ := hv
    have h0 : discreteInner k (coboundaryAdj k k' hk hk' α + coboundary β)
        (coboundaryAdj k k' hk hk' α + coboundary β) = 0 := by
      rw [discreteInner_add_left,
        discreteInner_coboundaryAdj_ker_eq_zero hkPrev hk hk' hkPrev_pos hk_pos hk'_pos α hxker,
        discreteInner_comm k (coboundary β),
        discreteInner_ker_coboundary_eq_zero hkPrev hk hk' hkPrev_pos hk_pos hk'_pos hxker β,
        add_zero]
    exact (discreteInner_self_eq_zero_iff hk_pos _).mp h0
  have hfin_rank : Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ (LinearMap.range L) =
      Module.finrank ℝ (DiscreteForm n (ℓ + 1)) := by
    rw [add_comm]; exact LinearMap.finrank_range_add_finrank_ker L
  have hle_fin : Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ S ≤
      Module.finrank ℝ (DiscreteForm n (ℓ + 1)) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, hdisj'.eq_bot, finrank_bot, add_zero]
    exact Submodule.finrank_le _
  exact Submodule.eq_of_le_of_finrank_le hle (by linarith)

/-- Hodge decomposition: every `(\ell + 1)`-form decomposes uniquely as
`\omega = \omega_1 + \omega_2 + \omega_3` with
`\omega_1 \in \mathrm{im}(\delta_{\ell+1}^*)`,
`\omega_2 \in \ker(\mathscr{L}_{\ell+1})`, and
`\omega_3 \in \mathrm{im}(\delta_\ell)`. -/
theorem hodge_decomposition_unique {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx) (hk'_pos : ∀ idx, 0 < k' idx)
    (ω : DiscreteForm n (ℓ + 1)) :
    ∃! p : DiscreteForm n (ℓ + 1) × DiscreteForm n (ℓ + 1) × DiscreteForm n (ℓ + 1),
      p.1 ∈ LinearMap.range (coboundaryAdj k k' hk hk') ∧
      p.2.1 ∈ LinearMap.ker (fullHodgeLaplacian kPrev k k' hkPrev hk hk') ∧
      p.2.2 ∈ LinearMap.range (coboundary (n := n) (ℓ := ℓ)) ∧
      ω = p.1 + p.2.1 + p.2.2 := by
  let L := fullHodgeLaplacian kPrev k k' hkPrev hk hk'
  have hdisj : Disjoint (LinearMap.ker L) (LinearMap.range L) := by
    rw [Submodule.disjoint_def]; intro x hxker hxran; obtain ⟨y, rfl⟩ := hxran
    have h0 : discreteInner k (L y) (L y) = 0 := by
      rw [fullHodgeLaplacian_selfAdjoint hkPrev hk hk' hkPrev_pos hk_pos,
        LinearMap.mem_ker.mp hxker, discreteInner_zero_right]
    exact (discreteInner_self_eq_zero_iff hk_pos _).mp h0
  have htop : LinearMap.ker L ⊔ LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hinf : Module.finrank ℝ (LinearMap.ker L ⊓ LinearMap.range L : Submodule ℝ _) = 0 := by
      rw [hdisj.eq_bot, finrank_bot]
    rw [← add_zero (Module.finrank ℝ (LinearMap.ker L ⊔ LinearMap.range L : Submodule ℝ _)),
      ← hinf, Submodule.finrank_sup_add_finrank_inf_eq, add_comm]
    exact LinearMap.finrank_range_add_finrank_ker L
  obtain ⟨ω₂, hω₂, r, hr, hsum⟩ :=
    Submodule.mem_sup.mp (show ω ∈ LinearMap.ker L ⊔ LinearMap.range L by rw [htop]; trivial)
  rw [range_fullHodgeLaplacian hkPrev hk hk' hkPrev_pos hk_pos hk'_pos] at hr
  obtain ⟨ω₁, hω₁, ω₃, hω₃, rfl⟩ := Submodule.mem_sup.mp hr
  refine ⟨(ω₁, ω₂, ω₃), ⟨hω₁, hω₂, hω₃, by rw [← hsum]; abel⟩, ?_⟩
  rintro ⟨a₁, a₂, a₃⟩ ⟨ha₁, ha₂, ha₃, heq⟩
  have hdiff : (a₁ - ω₁) + (a₂ - ω₂) + (a₃ - ω₃) = 0 := by
    calc (a₁ - ω₁) + (a₂ - ω₂) + (a₃ - ω₃) = (a₁ + a₂ + a₃) - (ω₁ + ω₂ + ω₃) := by abel
      _ = 0 := sub_eq_zero.mpr (by rw [← heq, ← hsum]; abel)
  obtain ⟨α, hα⟩ := Submodule.sub_mem _ ha₁ hω₁
  have hd2 : a₂ - ω₂ ∈ LinearMap.ker L := Submodule.sub_mem _ ha₂ hω₂
  obtain ⟨β, hβ⟩ := Submodule.sub_mem _ ha₃ hω₃
  have hnorm : discreteInner k (a₁ - ω₁) (a₁ - ω₁) + discreteInner k (a₂ - ω₂) (a₂ - ω₂) +
      discreteInner k (a₃ - ω₃) (a₃ - ω₃) = 0 := by
    have h0 : discreteInner k ((a₁ - ω₁) + (a₂ - ω₂) + (a₃ - ω₃))
        ((a₁ - ω₁) + (a₂ - ω₂) + (a₃ - ω₃)) = 0 := by rw [hdiff, discreteInner_zero_left]
    have h12 : discreteInner k (a₁ - ω₁) (a₂ - ω₂) = 0 := by
      rw [← hα]
      exact discreteInner_coboundaryAdj_ker_eq_zero hkPrev hk hk' hkPrev_pos hk_pos hk'_pos α hd2
    have h13 : discreteInner k (a₁ - ω₁) (a₃ - ω₃) = 0 := by
      rw [← hα, ← hβ]; exact discreteInner_coboundaryAdj_coboundary_eq_zero hk hk' hk_pos α β
    have h23 : discreteInner k (a₂ - ω₂) (a₃ - ω₃) = 0 := by
      rw [← hβ]
      exact discreteInner_ker_coboundary_eq_zero hkPrev hk hk' hkPrev_pos hk_pos hk'_pos hd2 β
    have h21 : discreteInner k (a₂ - ω₂) (a₁ - ω₁) = 0 := by rw [discreteInner_comm, h12]
    have h31 : discreteInner k (a₃ - ω₃) (a₁ - ω₁) = 0 := by rw [discreteInner_comm, h13]
    have h32 : discreteInner k (a₃ - ω₃) (a₂ - ω₂) = 0 := by rw [discreteInner_comm, h23]
    simp only [discreteInner_add_left, discreteInner_add_right,
      h12, h13, h23, h21, h31, h32, add_zero, zero_add] at h0; exact h0
  have hn1 := discreteInner_self_nonneg (fun idx ↦ (hk_pos idx).le) (a₁ - ω₁)
  have hn2 := discreteInner_self_nonneg (fun idx ↦ (hk_pos idx).le) (a₂ - ω₂)
  have hn3 := discreteInner_self_nonneg (fun idx ↦ (hk_pos idx).le) (a₃ - ω₃)
  exact Prod.ext (sub_eq_zero.mp ((discreteInner_self_eq_zero_iff hk_pos _).mp (by linarith)))
    (Prod.ext (sub_eq_zero.mp ((discreteInner_self_eq_zero_iff hk_pos _).mp (by linarith)))
      (sub_eq_zero.mp ((discreteInner_self_eq_zero_iff hk_pos _).mp (by linarith))))

/-! ### Discrete cohomology isomorphism -/

/-- Cochain inclusion `\mathrm{im}(\delta_\ell) \le \ker(\delta_{\ell+1})`. -/
theorem range_coboundary_le_ker_coboundary {n ℓ : ℕ} :
    LinearMap.range (coboundary (n := n) (ℓ := ℓ)) ≤
      LinearMap.ker (coboundary (n := n) (ℓ := ℓ + 1)) := by
  rintro _ ⟨ω, rfl⟩
  exact LinearMap.mem_ker.mpr (coboundary_coboundary ω)

/-- The discrete cohomology space `\ker(\delta_{\ell+1}) / \mathrm{im}(\delta_\ell)` in degree
`\ell + 1`. -/
abbrev DiscreteCohomology (n ℓ : ℕ) :=
  (LinearMap.ker (coboundary (n := n) (ℓ := ℓ + 1))) ⧸
    ((LinearMap.range (coboundary (n := n) (ℓ := ℓ))).comap
      (LinearMap.ker (coboundary (n := n) (ℓ := ℓ + 1))).subtype)

/-- Discrete Hodge isomorphism identifying the discrete cohomology
`\ker(\delta_{\ell+1}) / \mathrm{im}(\delta_\ell)` with the space of harmonic forms
`\ker(\mathscr{L}_{\ell+1})`. -/
noncomputable def discreteCohomologyEquiv {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx)
    (hk'_pos : ∀ idx, 0 < k' idx) :
    DiscreteCohomology n ℓ ≃ₗ[ℝ]
      LinearMap.ker (fullHodgeLaplacian kPrev k k' hkPrev hk hk') := by
  let L := fullHodgeLaplacian kPrev k k' hkPrev hk hk'
  let Z := LinearMap.ker (coboundary (n := n) (ℓ := ℓ + 1))
  let B := (LinearMap.range (coboundary (n := n) (ℓ := ℓ))).comap Z.subtype
  have hle : LinearMap.ker L ≤ Z := fun ω hω ↦
    ((ker_fullHodgeLaplacian hkPrev hk hk' hkPrev_pos hk_pos hk'_pos).le hω).1
  let φ : LinearMap.ker L →ₗ[ℝ] DiscreteCohomology n ℓ := B.mkQ.comp (Submodule.inclusion hle)
  refine (LinearEquiv.ofBijective φ ⟨?_, ?_⟩).symm
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hxB : Submodule.inclusion hle x ∈ B := by
      simpa [φ, Submodule.ker_mkQ] using LinearMap.mem_ker.mp hx
    obtain ⟨β, hβ⟩ := Submodule.mem_comap.mp hxB
    have hβ' : coboundary β = x.1 := hβ
    have h0 : discreteInner k x.1 x.1 = 0 :=
      (congrArg (discreteInner k x.1) hβ'.symm).trans
        (discreteInner_ker_coboundary_eq_zero hkPrev hk hk' hkPrev_pos hk_pos hk'_pos x.2 β)
    exact Subtype.ext ((discreteInner_self_eq_zero_iff hk_pos x.1).mp h0)
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective B q
    obtain ⟨⟨ω₁, ω₂, ω₃⟩, ⟨hω₁, hω₂, hω₃, hz⟩, -⟩ :=
      hodge_decomposition_unique hkPrev hk hk' hkPrev_pos hk_pos hk'_pos z.1
    obtain ⟨α, rfl⟩ := hω₁
    obtain ⟨β, rfl⟩ := hω₃
    have hcob_z : coboundary z.1 = 0 := LinearMap.mem_ker.mp z.2
    have hcob_ω₂ : coboundary ω₂ = 0 := LinearMap.mem_ker.mp (hle hω₂)
    have hcob_ω₁ : coboundary (coboundaryAdj k k' hk hk' α) = 0 := by
      have h := congrArg (coboundary (n := n) (ℓ := ℓ + 1)) hz
      rw [hcob_z, map_add, map_add, hcob_ω₂, coboundary_coboundary, add_zero, add_zero] at h
      exact h.symm
    have hω₁_zero : coboundaryAdj k k' hk hk' α = 0 := by
      apply (discreteInner_self_eq_zero_iff hk_pos _).mp
      rw [discreteInner_coboundaryAdj_left hk hk' hk_pos, hcob_ω₁, discreteInner_zero_right]
    refine ⟨⟨ω₂, hω₂⟩, ?_⟩
    have hdiff : Submodule.inclusion hle ⟨ω₂, hω₂⟩ - z ∈ B := by
      rw [Submodule.mem_comap]
      refine ⟨-β, ?_⟩
      change coboundary (-β) = ω₂ - z.1
      rw [map_neg, hz, hω₁_zero, zero_add]
      abel
    exact (Submodule.Quotient.eq B).mpr hdiff

/-- The inverse of `discreteCohomologyEquiv` sends a harmonic form to its discrete cohomology
class. -/
@[simp]
theorem discreteCohomologyEquiv_symm_apply {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx)
    (hk'_pos : ∀ idx, 0 < k' idx)
    (ω : LinearMap.ker (fullHodgeLaplacian kPrev k k' hkPrev hk hk')) :
    (discreteCohomologyEquiv hkPrev hk hk' hkPrev_pos hk_pos hk'_pos).symm ω =
      Submodule.Quotient.mk ⟨ω.1,
        ((ker_fullHodgeLaplacian hkPrev hk hk' hkPrev_pos hk_pos hk'_pos).le ω.2).1⟩ := by
  rfl

/-- Equality of dimension between discrete cohomology and the harmonic space (`(\ell + 1)`-st
Betti number). -/
theorem finrank_discreteCohomology_eq {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx)
    (hk'_pos : ∀ idx, 0 < k' idx) :
    Module.finrank ℝ (DiscreteCohomology n ℓ) =
      Module.finrank ℝ (LinearMap.ker (fullHodgeLaplacian kPrev k k' hkPrev hk hk')) :=
  (discreteCohomologyEquiv hkPrev hk hk' hkPrev_pos hk_pos hk'_pos).finrank_eq

/-! ### Nonzero eigenspaces and up/down duality -/

/-- Adjoint cochain identity `\delta_\ell^* \circ \delta_{\ell+1}^* = 0`. -/
theorem coboundaryAdj_coboundaryAdj {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx)
    (ω : DiscreteForm n (ℓ + 2)) :
    coboundaryAdj kPrev k hkPrev hk (coboundaryAdj k k' hk hk' ω) = 0 := by
  apply (discreteInner_self_eq_zero_iff hkPrev_pos _).mp
  rw [discreteInner_coboundaryAdj_left hkPrev hk hkPrev_pos,
    discreteInner_coboundaryAdj_left hk hk' hk_pos, coboundary_coboundary,
    discreteInner_zero_right]

/-- Annihilation identity `\mathscr{L}_{\ell+1}^{\mathrm{down}} \circ
\mathscr{L}_{\ell+1}^{\mathrm{up}} = 0`. -/
theorem downHodgeLaplacian_comp_upHodgeLaplacian {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx) :
    downHodgeLaplacian kPrev k hkPrev hk ∘ₗ upHodgeLaplacian k k' hk hk' = 0 := by
  ext ω : 1
  simp [coboundaryAdj_coboundaryAdj hkPrev hk hk' hkPrev_pos hk_pos (coboundary ω)]

/-- Annihilation identity `\mathscr{L}_{\ell+1}^{\mathrm{up}} \circ
\mathscr{L}_{\ell+1}^{\mathrm{down}} = 0`. -/
theorem upHodgeLaplacian_comp_downHodgeLaplacian {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k') :
    upHodgeLaplacian k k' hk hk' ∘ₗ downHodgeLaplacian kPrev k hkPrev hk = 0 := by
  ext ω : 1
  simp [coboundary_coboundary]

/-- Nonzero `\mu`-eigenspaces of `\mathscr{L}_{\ell+1}^{\mathrm{up}}` and
`\mathscr{L}_{\ell+1}^{\mathrm{down}}` have trivial intersection. -/
theorem disjoint_eigenspace_up_down {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    {μ : ℝ} (hμ : μ ≠ 0) :
    Disjoint (Module.End.eigenspace (upHodgeLaplacian k k' hk hk') μ)
      (Module.End.eigenspace (downHodgeLaplacian kPrev k hkPrev hk) μ) := by
  rw [Submodule.disjoint_def]
  intro ω hup hdown
  rw [Module.End.mem_eigenspace_iff] at hup hdown
  have h0 : upHodgeLaplacian k k' hk hk' (downHodgeLaplacian kPrev k hkPrev hk ω) = 0 :=
    LinearMap.congr_fun (upHodgeLaplacian_comp_downHodgeLaplacian hkPrev hk hk') ω
  rw [hdown, map_smul, hup, smul_smul] at h0
  exact (smul_eq_zero.mp h0).resolve_left (mul_ne_zero hμ hμ)

/-- For any nonzero `\mu \neq 0`, the `\mu`-eigenspace of `\mathscr{L}_{\ell+1}` splits as the
supremum of the `\mu`-eigenspaces of `\mathscr{L}_{\ell+1}^{\mathrm{up}}` and
`\mathscr{L}_{\ell+1}^{\mathrm{down}}`. -/
theorem eigenspace_fullHodgeLaplacian_eq_sup {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx)
    {μ : ℝ} (hμ : μ ≠ 0) :
    Module.End.eigenspace (fullHodgeLaplacian kPrev k k' hkPrev hk hk') μ =
      Module.End.eigenspace (upHodgeLaplacian k k' hk hk') μ ⊔
        Module.End.eigenspace (downHodgeLaplacian kPrev k hkPrev hk) μ := by
  let Lup := upHodgeLaplacian k k' hk hk'
  let Ldown := downHodgeLaplacian kPrev k hkPrev hk
  let L := fullHodgeLaplacian kPrev k k' hkPrev hk hk'
  have hdu : ∀ v, Ldown (Lup v) = 0 :=
    LinearMap.congr_fun (downHodgeLaplacian_comp_upHodgeLaplacian hkPrev hk hk' hkPrev_pos hk_pos)
  have hud : ∀ v, Lup (Ldown v) = 0 :=
    LinearMap.congr_fun (upHodgeLaplacian_comp_downHodgeLaplacian hkPrev hk hk')
  apply le_antisymm
  · intro ω hω
    rw [Module.End.mem_eigenspace_iff] at hω
    refine Submodule.mem_sup.mpr ⟨μ⁻¹ • Lup ω, ?_, μ⁻¹ • Ldown ω, ?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, map_smul]
      have h1 : Lup (L ω) = Lup (Lup ω) := by
        dsimp only [L]
        rw [fullHodgeLaplacian_apply, map_add, show Lup (Ldown ω) = 0 from hud ω, add_zero]
      have h2 : μ⁻¹ • Lup (Lup ω) = Lup ω := by
        rw [← h1, hω, map_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    · rw [Module.End.mem_eigenspace_iff, map_smul]
      have h1 : Ldown (L ω) = Ldown (Ldown ω) := by
        dsimp only [L]
        rw [fullHodgeLaplacian_apply, map_add, show Ldown (Lup ω) = 0 from hdu ω, zero_add]
      have h2 : μ⁻¹ • Ldown (Ldown ω) = Ldown ω := by
        rw [← h1, hω, map_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    · rw [← smul_add, ← fullHodgeLaplacian_apply kPrev k k' hkPrev hk hk' ω]
      change μ⁻¹ • L ω = ω
      rw [hω, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  · refine sup_le (fun u hu ↦ ?_) (fun v hv ↦ ?_)
    · rw [Module.End.mem_eigenspace_iff] at hu ⊢
      have h0 : Ldown u = 0 := by
        calc Ldown u = Ldown ((μ⁻¹ * μ) • u) := by rw [inv_mul_cancel₀ hμ, one_smul]
          _ = μ⁻¹ • Ldown (μ • u) := by rw [← smul_smul, map_smul]
          _ = 0 := by rw [← hu, hdu, smul_zero]
      rw [fullHodgeLaplacian_apply]
      change Lup u + Ldown u = μ • u
      rw [hu, h0, add_zero]
    · rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have h0 : Lup v = 0 := by
        calc Lup v = Lup ((μ⁻¹ * μ) • v) := by rw [inv_mul_cancel₀ hμ, one_smul]
          _ = μ⁻¹ • Lup (μ • v) := by rw [← smul_smul, map_smul]
          _ = 0 := by rw [← hv, hud, smul_zero]
      rw [fullHodgeLaplacian_apply]
      change Lup v + Ldown v = μ • v
      rw [h0, hv, zero_add]

/-- Multiplicity additivity for nonzero eigenvalues `\mu \neq 0` of `\mathscr{L}_{\ell+1}`:
the `\mu`-multiplicity equals the sum of the `\mu`-multiplicities of
`\mathscr{L}_{\ell+1}^{\mathrm{up}}` and `\mathscr{L}_{\ell+1}^{\mathrm{down}}`. -/
theorem finrank_eigenspace_fullHodgeLaplacian {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    {k' : (Fin (ℓ + 3) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hkPrev_pos : ∀ idx, 0 < kPrev idx) (hk_pos : ∀ idx, 0 < k idx)
    {μ : ℝ} (hμ : μ ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (fullHodgeLaplacian kPrev k k' hkPrev hk hk') μ) =
      Module.finrank ℝ (Module.End.eigenspace (upHodgeLaplacian k k' hk hk') μ) +
        Module.finrank ℝ (Module.End.eigenspace (downHodgeLaplacian kPrev k hkPrev hk) μ) := by
  rw [eigenspace_fullHodgeLaplacian_eq_sup hkPrev hk hk' hkPrev_pos hk_pos hμ]
  have hdisj := disjoint_eigenspace_up_down hkPrev hk hk' hμ
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Module.End.eigenspace (upHodgeLaplacian k k' hk hk') μ)
    (Module.End.eigenspace (downHodgeLaplacian kPrev k hkPrev hk) μ)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h
  exact h

/-- Linear isomorphism between the nonzero `\mu`-eigenspace of
`\mathscr{L}_{\ell+1}^{\mathrm{down}}` and the `\mu`-eigenspace of `\mathscr{L}_\ell^{\mathrm{up}}`
given by `\delta_\ell^*` with inverse `\mu^{-1} \delta_\ell`. -/
noncomputable def eigenspaceDownEquivUp {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k)
    {μ : ℝ} (hμ : μ ≠ 0) :
    Module.End.eigenspace (downHodgeLaplacian kPrev k hkPrev hk) μ ≃ₗ[ℝ]
      Module.End.eigenspace (upHodgeLaplacian kPrev k hkPrev hk) μ where
  toFun ω := ⟨coboundaryAdj kPrev k hkPrev hk ω.1, by
    rw [Module.End.mem_eigenspace_iff, upHodgeLaplacian_apply, ← downHodgeLaplacian_apply,
      Module.End.mem_eigenspace_iff.mp ω.2, map_smul]⟩
  map_add' ω η := Subtype.ext (map_add _ ω.1 η.1)
  map_smul' c ω := Subtype.ext (map_smul _ c ω.1)
  invFun η := ⟨μ⁻¹ • coboundary η.1, by
    rw [Module.End.mem_eigenspace_iff, map_smul, downHodgeLaplacian_apply,
      ← upHodgeLaplacian_apply, Module.End.mem_eigenspace_iff.mp η.2, map_smul, smul_smul,
      inv_mul_cancel₀ hμ, one_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul]⟩
  left_inv ω := Subtype.ext <| by
    dsimp only
    rw [← downHodgeLaplacian_apply, Module.End.mem_eigenspace_iff.mp ω.2, smul_smul,
      inv_mul_cancel₀ hμ, one_smul]
  right_inv η := Subtype.ext <| by
    dsimp only
    rw [map_smul, ← upHodgeLaplacian_apply, Module.End.mem_eigenspace_iff.mp η.2, smul_smul,
      inv_mul_cancel₀ hμ, one_smul]

@[simp]
theorem eigenspaceDownEquivUp_apply {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k)
    {μ : ℝ} (hμ : μ ≠ 0)
    (ω : Module.End.eigenspace (downHodgeLaplacian kPrev k hkPrev hk) μ) :
    (eigenspaceDownEquivUp hkPrev hk hμ ω : DiscreteForm n ℓ) =
      coboundaryAdj kPrev k hkPrev hk ω.1 := by
  rfl

@[simp]
theorem eigenspaceDownEquivUp_symm_apply {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k)
    {μ : ℝ} (hμ : μ ≠ 0)
    (η : Module.End.eigenspace (upHodgeLaplacian kPrev k hkPrev hk) μ) :
    ((eigenspaceDownEquivUp hkPrev hk hμ).symm η : DiscreteForm n (ℓ + 1)) =
      μ⁻¹ • coboundary η.1 := by
  rfl

/-- Equality of nonzero `\mu`-eigenvalue multiplicities between
`\mathscr{L}_{\ell+1}^{\mathrm{down}}` and `\mathscr{L}_\ell^{\mathrm{up}}`. -/
theorem finrank_eigenspace_downHodgeLaplacian_eq_upHodgeLaplacian {n ℓ : ℕ}
    {kPrev : (Fin (ℓ + 1) → Fin n) → ℝ} {k : (Fin (ℓ + 2) → Fin n) → ℝ}
    (hkPrev : IsSymmetricWeight kPrev) (hk : IsSymmetricWeight k)
    {μ : ℝ} (hμ : μ ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (downHodgeLaplacian kPrev k hkPrev hk) μ) =
      Module.finrank ℝ (Module.End.eigenspace (upHodgeLaplacian kPrev k hkPrev hk) μ) :=
  (eigenspaceDownEquivUp hkPrev hk hμ).finrank_eq

/-! ### Example 1: Graph Laplacians and `0`-th Betti number for `ℓ = 0` -/

/-- For a `0`-form `f`, the discrete coboundary `(\delta_0 f)(i, j) = f(j) - f(i)`. -/
theorem coboundary_ofZeroForm_apply {n : ℕ} (f : Fin n → ℝ) (i j : Fin n) :
    (coboundary (ofZeroForm f)).1 ![i, j] = f j - f i := by
  simp only [coboundary_apply, ofZeroForm_apply]; rw [Fin.sum_univ_two]; simp [sub_eq_add_neg]

private lemma upHodgeLaplacian_zeroForm_apply {n : ℕ} (k₀ : (Fin 1 → Fin n) → ℝ)
    (k₁ : (Fin 2 → Fin n) → ℝ) (hk₁ : IsSymmetricWeight k₁) (f : Fin n → ℝ) (i : Fin n) :
    (upHodgeLaplacian k₀ k₁ (isSymmetricWeight_zero _) hk₁ (ofZeroForm f)).1 ![i] =
      ∑ j : Fin n, (k₁ ![i, j] / k₀ ![i]) * (f i - f j) := by
  simp only [upHodgeLaplacian_apply, coboundaryAdj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcons : Fin.cons j ![i] = ![j, i] := by ext a; fin_cases a <;> rfl
  have hsym : k₁ ![j, i] = k₁ ![i, j] := by
    rw [← (by ext a; fin_cases a <;> rfl : ![i, j] ∘ Equiv.swap (0 : Fin 2) 1 = ![j, i]),
      (isSymmetricWeight_iff k₁).mp hk₁]
  rw [hcons, hsym, coboundary_ofZeroForm_apply]

/-- For constant vertex weights `k_0 ≡ 1` and symmetric edge weights `k_1`, the `0`-th Hodge
Laplacian recovers both the pointwise difference sum and the unnormalized graph Laplacian
`(D - K) f`. -/
theorem upHodgeLaplacian_unnormalized_zeroForm {n : ℕ}
    (k₁ : (Fin 2 → Fin n) → ℝ) (hk₁ : IsSymmetricWeight k₁) (f : Fin n → ℝ) (i : Fin n) :
    (upHodgeLaplacian (fun _ : Fin 1 → Fin n ↦ (1 : ℝ)) k₁
      (isSymmetricWeight_zero _) hk₁ (ofZeroForm f)).1 ![i] =
      ∑ j : Fin n, k₁ ![i, j] * (f i - f j) ∧
    (upHodgeLaplacian (fun _ : Fin 1 → Fin n ↦ (1 : ℝ)) k₁
      (isSymmetricWeight_zero _) hk₁ (ofZeroForm f)).1 ![i] =
      (∑ j : Fin n, k₁ ![i, j]) * f i - ∑ j : Fin n, k₁ ![i, j] * f j := by
  have hdiff :
      (upHodgeLaplacian (fun _ : Fin 1 → Fin n ↦ (1 : ℝ)) k₁
        (isSymmetricWeight_zero _) hk₁ (ofZeroForm f)).1 ![i] =
        ∑ j : Fin n, k₁ ![i, j] * (f i - f j) := by
    rw [upHodgeLaplacian_zeroForm_apply]; simp
  refine ⟨hdiff, ?_⟩
  rw [hdiff, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ by ring

/-- For degree vertex weights `k_0(i) = d_i := ∑ j, k_1(i, j)` with nonsingular degree matrix
(`∀ i, d_i ≠ 0`) and symmetric edge weights `k_1`, the `0`-th Hodge Laplacian recovers both the
normalized difference sum and the random-walk graph Laplacian `(I_n - D⁻¹ K) f`. -/
theorem upHodgeLaplacian_randomWalk_zeroForm {n : ℕ}
    (k₁ : (Fin 2 → Fin n) → ℝ) (hk₁ : IsSymmetricWeight k₁)
    (hd : ∀ i : Fin n, ∑ r : Fin n, k₁ ![i, r] ≠ 0) (f : Fin n → ℝ) (i : Fin n) :
    (upHodgeLaplacian
      (fun idx : Fin 1 → Fin n ↦ ∑ j : Fin n, k₁ ![idx 0, j]) k₁
      (isSymmetricWeight_zero _) hk₁ (ofZeroForm f)).1 ![i] =
      ∑ j : Fin n, (k₁ ![i, j] / (∑ r : Fin n, k₁ ![i, r])) * (f i - f j) ∧
    (upHodgeLaplacian
      (fun idx : Fin 1 → Fin n ↦ ∑ j : Fin n, k₁ ![idx 0, j]) k₁
      (isSymmetricWeight_zero _) hk₁ (ofZeroForm f)).1 ![i] =
      f i - ∑ j : Fin n, (k₁ ![i, j] / (∑ r : Fin n, k₁ ![i, r])) * f j := by
  have hdiff :
      (upHodgeLaplacian
        (fun idx : Fin 1 → Fin n ↦ ∑ j : Fin n, k₁ ![idx 0, j]) k₁
        (isSymmetricWeight_zero _) hk₁ (ofZeroForm f)).1 ![i] =
        ∑ j : Fin n, (k₁ ![i, j] / (∑ r : Fin n, k₁ ![i, r])) * (f i - f j) :=
    upHodgeLaplacian_zeroForm_apply _ k₁ hk₁ f i
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  have hsum :
      ∑ j : Fin n, (k₁ ![i, j] / (∑ r : Fin n, k₁ ![i, r])) * (f i - f j) =
        (∑ j : Fin n, k₁ ![i, j] / (∑ r : Fin n, k₁ ![i, r])) * f i -
          ∑ j : Fin n, (k₁ ![i, j] / (∑ r : Fin n, k₁ ![i, r])) * f j := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ by ring
  have hnorm : ∑ j : Fin n, k₁ ![i, j] / (∑ r : Fin n, k₁ ![i, r]) = 1 := by
    simp only [div_eq_mul_inv]
    rw [← sum_mul, mul_inv_cancel₀ (hd i)]
  rw [hsum, hnorm, one_mul]

/-- For strictly positive vertex weights `k_0` and symmetric strictly positive edge weights `k_1`,
the kernel of the `0`-th Hodge Laplacian `\mathscr{L}_0` is spanned by the constant `0`-form `1`. -/
theorem ker_upHodgeLaplacian_zeroForm {n : ℕ}
    {k₀ : (Fin 1 → Fin n) → ℝ} {k₁ : (Fin 2 → Fin n) → ℝ}
    (hk₁ : IsSymmetricWeight k₁)
    (hk₀_pos : ∀ idx, 0 < k₀ idx) (hk₁_pos : ∀ idx, 0 < k₁ idx) :
    LinearMap.ker (upHodgeLaplacian k₀ k₁ (isSymmetricWeight_zero k₀) hk₁) =
      Submodule.span ℝ {ofZeroForm (fun _ ↦ 1)} := by
  apply le_antisymm
  · intro ω hω
    have h0 :
        discreteInner k₀ ω (upHodgeLaplacian k₀ k₁ (isSymmetricWeight_zero k₀) hk₁ ω) = 0 := by
      rw [LinearMap.mem_ker.mp hω, discreteInner_zero_right]
    rw [discreteInner_upHodgeLaplacian_right (isSymmetricWeight_zero k₀) hk₁ hk₀_pos] at h0
    have hcob : coboundary ω = 0 := (discreteInner_self_eq_zero_iff hk₁_pos _).mp h0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hω0 : ω = 0 := by ext idx; exact Fin.elim0 (idx 0)
      rw [hω0]
      exact Submodule.zero_mem _
    · let i₀ : Fin n := ⟨0, hn⟩
      have hrepr : ω = ofZeroForm (fun i ↦ ω.1 ![i]) := by
        ext idx
        simp only [ofZeroForm_apply]
        exact congrArg ω.1 (funext fun a ↦ by rw [Fin.eq_zero a]; rfl)
      refine Submodule.mem_span_singleton.mpr ⟨ω.1 ![i₀], ?_⟩
      ext idx
      have hd : ω.1 ![idx 0] - ω.1 ![i₀] = 0 := by
        rw [← coboundary_ofZeroForm_apply (fun i ↦ ω.1 ![i]) i₀ (idx 0), ← hrepr, hcob]
        rfl
      have hidx : ω.1 idx = ω.1 ![idx 0] :=
        congrArg ω.1 (funext fun a ↦ by rw [Fin.eq_zero a]; rfl)
      simp only [DiscreteForm.coe_smul, ofZeroForm_apply, mul_one, hidx]
      linarith
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, upHodgeLaplacian_apply]
    have hcob : coboundary (ofZeroForm (fun _ : Fin n ↦ (1 : ℝ))) = 0 := by
      ext idx
      simp [coboundary_apply, Fin.sum_univ_two]
    rw [hcob, map_zero]

/-- For `n > 0`, strictly positive vertex weights `k_0`, and symmetric strictly positive edge
weights `k_1`, the kernel of `\mathscr{L}_0` is one-dimensional (`0`-th Betti number equal to `1`,
and in particular `\dim(\ker(D - K)) = 1` for `k_0 \equiv 1`). -/
theorem finrank_ker_upHodgeLaplacian_zeroForm_eq_one {n : ℕ} (hn : 0 < n)
    {k₀ : (Fin 1 → Fin n) → ℝ} {k₁ : (Fin 2 → Fin n) → ℝ}
    (hk₁ : IsSymmetricWeight k₁)
    (hk₀_pos : ∀ idx, 0 < k₀ idx) (hk₁_pos : ∀ idx, 0 < k₁ idx) :
    Module.finrank ℝ (LinearMap.ker (upHodgeLaplacian k₀ k₁ (isSymmetricWeight_zero k₀) hk₁)) =
      1 := by
  rw [ker_upHodgeLaplacian_zeroForm hk₁ hk₀_pos hk₁_pos]
  refine finrank_span_singleton fun h0 ↦ ?_
  have h1 : (ofZeroForm (fun _ : Fin n ↦ (1 : ℝ))).1 ![⟨0, hn⟩] = 0 := by rw [h0]; rfl
  norm_num at h1

end Papers.arxiv_2504_03427
