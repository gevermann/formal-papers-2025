module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_22308.GaussianBijections
public import Papers.arxiv_2510_22308.Hypermaps

/-!
# Non-Crossing Annular Permutations and Minimal-Odd-Cut Parity Lemmas

Formalization of the first part of Section 3.2 of Rahman, Munoz George, and Mingo
(`arXiv:2510.22308`, 2025-10-25): the non-crossing annular permutation sets `NC^{δ,p}(n, -n)`,
`NC^{T,p}(n)`, and `NC^{K,p}(n)` together with their literal variants (Definition 13), and the
minimal-odd-cut parity lemmas for bipartite orientable (`ã_{1,p}(n)`) and non-orientable
(`b̃_{k,p}(n)`) ribbon graphs used in the proof of Proposition 9.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `ncSymAnnularP_literal`, `ncSymAnnularP`, `ncTorusPermSlice`, `ncTorusPerm`,
  `ncKleinPermSlice`, `ncKleinPerm`, `ncKleinPermLiteral`, `ncKleinPermNoFixpointUpperLiteral`,
  `ncKleinPermWithoutNoFixpoint`:
  non-crossing annular permutation sets from Definition 13 and literal variants, together with
  `no_self_mirror_sameCycle_of_conj_of_no_fixpoint`,
  `no_self_mirror_sameCycle_of_mem_ncSymAnnularP`, and `eq_of_mem_ncKleinPermSlice`.
- `exists_min_even_crossing_lt_of_mem_bipartiteOrientable`,
  `exists_even_crossing_lt_of_mem_bipartiteOrientable`,
  `exists_odd_crossing_lt_of_mem_bipartiteOrientable`,
  `exists_even_pos_of_mem_bipartiteNonorientable`,
  `exists_odd_pos_of_mem_bipartiteNonorientable`:
  minimal-odd-cut parity lemmas for `ã_{1,p}(n)` and `b̃_{k,p}(n)`.

## Source correspondence

- `AnnularPairings.tex` (Section 3.2, lines 976–1118):
  - Definition 13 (lines 980–990): `ncSymAnnularP`, `ncTorusPerm`, `ncKleinPerm` (and literal
    variants).
  - Minimal-odd-cut parity proofs (lines 1063–1065, 1117):
    `exists_min_even_crossing_lt_of_mem_bipartiteOrientable`,
    `exists_even_pos_of_mem_bipartiteNonorientable`.

## Formalization Notes

- Statement discrepancy in Definition 13 (line 983) and `NC^{K,p}(n)` (lines 987–988):
  `IsDeltaSymmetric` forbids 2-cycles `(-r, r)` but allows `4+`-cycles with `π x = tau0 n x`
  (`(tau0 n * π) x = x`), whereas elements of `b̂_{k,p}(n)` require `tau0 n * τ₁` fixed-point-free.
  Both literal (`ncSymAnnularP_literal`, `ncKleinPermWithoutNoFixpoint`) and repaired
  (`ncSymAnnularP`, `ncKleinPerm`) sets are defined here; separation witnesses are proved in
  `Papers.arxiv_2510_22308.HypermapBijections`.
- Statement discrepancies in Definition 13 for `NC^{K,p}(n)` (lines 987–988): the printed
  definition requires `π(u) = -v` instead of `π⁻¹(u) = -v` (matching `π⁻¹(a) ∈ [n]` on the next
  line) and restricts the union to `1 ≤ u < v < n` instead of `1 ≤ u < v ≤ n`. Both literal
  (`ncKleinPermLiteral`, `ncKleinPermNoFixpointUpperLiteral`) and repaired (`ncKleinPerm`) sets are
  defined here.
-/

public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset TauCeti

/-! ### Definition 13: Non-Crossing Annular Permutations and Literal Variants -/

section Definition13

/-- Literal `NC^{δ,p}(n, -n)` from Definition 13 (`NC^δ(n, -n)` with `orbitCount π = 2 * p`),
without forbidding fixed points of `tau0 n * π` from `4+`-cycles. -/
@[expose] def ncSymAnnularP_literal (p n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) | π ∈ ncSymAnnular n ∧ TauCeti.orbitCount π = 2 * p}

/-- Definitional equality for `ncSymAnnularP_literal`. -/
theorem ncSymAnnularP_literal_def (p n : ℕ) :
    ncSymAnnularP_literal p n =
      {π : Equiv.Perm (Fin n × Bool) | π ∈ ncSymAnnular n ∧ TauCeti.orbitCount π = 2 * p} := rfl

/-- Membership characterization for `ncSymAnnularP_literal`. -/
@[simp, grind =] theorem mem_ncSymAnnularP_literal_iff {p n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncSymAnnularP_literal p n ↔ π ∈ ncSymAnnular n ∧ TauCeti.orbitCount π = 2 * p := Iff.rfl

/-- Decidability of membership in `ncSymAnnularP_literal p n`. -/
instance instDecidablePredMemNcSymAnnularPLiteral (p n : ℕ) :
    DecidablePred (· ∈ ncSymAnnularP_literal p n) := fun π ↦
  decidable_of_iff (π ∈ ncSymAnnular n ∧ computedOrbitCount π = 2 * p)
    (by simp [computedOrbitCount_eq_orbitCount])

/-- Repaired symmetric non-crossing annular permutations `NC^{δ,p}(n, -n)`: elements of
`ncSymAnnular n` with `2 * p` cycles such that `tau0 n * π` is fixed-point-free. -/
@[expose] def ncSymAnnularP (p n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) |
    π ∈ ncSymAnnular n ∧ TauCeti.orbitCount π = 2 * p ∧ ∀ x, (tau0 n * π) x ≠ x}

/-- Definitional equality for `ncSymAnnularP`. -/
theorem ncSymAnnularP_def (p n : ℕ) :
    ncSymAnnularP p n =
      {π : Equiv.Perm (Fin n × Bool) |
        π ∈ ncSymAnnular n ∧ TauCeti.orbitCount π = 2 * p ∧ ∀ x, (tau0 n * π) x ≠ x} := rfl

/-- Membership characterization for `ncSymAnnularP`. -/
@[simp, grind =] theorem mem_ncSymAnnularP_iff {p n : ℕ} {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncSymAnnularP p n ↔
      π ∈ ncSymAnnular n ∧ TauCeti.orbitCount π = 2 * p ∧ ∀ x, (tau0 n * π) x ≠ x := Iff.rfl

/-- Decidability of membership in `ncSymAnnularP p n`. -/
instance instDecidablePredMemNcSymAnnularP (p n : ℕ) :
    DecidablePred (· ∈ ncSymAnnularP p n) := fun π ↦
  decidable_of_iff (π ∈ ncSymAnnular n ∧ computedOrbitCount π = 2 * p ∧ ∀ x, (tau0 n * π) x ≠ x)
    (by simp [computedOrbitCount_eq_orbitCount])

/-- Every element of `ncSymAnnularP p n` belongs to `ncSymAnnularP_literal p n`. -/
theorem ncSymAnnularP_subset_literal (p n : ℕ) :
    ncSymAnnularP p n ⊆ ncSymAnnularP_literal p n := fun _ h ↦ ⟨h.1, h.2.1⟩

/-- If `tau0 n * π * tau0 n = π⁻¹` and `tau0 n * π` is fixed-point-free, no cycle of `π` meets
its `tau0 n`-negation (`∀ x, ¬ π.SameCycle x (tau0 n x)`). In particular this holds for every
`π ∈ ncSymAnnularP p n` and every `π ∈ ncKleinPerm p n`. -/
theorem no_self_mirror_sameCycle_of_conj_of_no_fixpoint {n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} (hconj : tau0 n * π * tau0 n = π⁻¹)
    (hne : ∀ x, (tau0 n * π) x ≠ x) (x : Fin n × Bool) :
    ¬ π.SameCycle x (tau0 n x) := by
  rintro ⟨k, hk⟩
  have hpow_conj : ∀ m : ℤ, tau0 n * (π ^ m) * tau0 n = π ^ (-m) := fun m ↦ by
    have hp : ∀ σ : Equiv.Perm (Fin n × Bool), (tau0 n).permCongrHom σ = tau0 n * σ * tau0 n :=
      fun σ ↦ Equiv.ext fun z ↦ by simp [Equiv.permCongrHom_coe, Equiv.Perm.mul_apply]
    have hmap := map_zpow (tau0 n).permCongrHom π m
    rw [hp, hp, hconj, inv_zpow, ← zpow_neg] at hmap
    exact hmap
  have hpow_conj' : ∀ m : ℤ, tau0 n ((π ^ m) x) = (π ^ (-m)) (tau0 n x) := fun m ↦ by
    have h1 := DFunLike.congr_fun (hpow_conj m) (tau0 n x)
    simpa [Equiv.Perm.mul_apply, tau0_involutive] using h1
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · let y := (π ^ m) x
    have hy : tau0 n y = y := by
      dsimp only [y]
      rw [hpow_conj' m, ← hk, hm]
      change (π ^ (-m) * π ^ (m + m)) x = (π ^ m) x
      rw [← zpow_add, show -m + (m + m) = m by omega]
    exact tau0_apply_ne n y hy
  · let y := (π ^ m) x
    have hy : (tau0 n * π) y = y := by
      rw [Equiv.Perm.mul_apply]
      have h1 : π y = (π ^ (m + 1)) x := by
        change (π * π ^ m) x = (π ^ (m + 1)) x
        rw [← zpow_one_add, add_comm 1 m]
      rw [h1, hpow_conj' (m + 1), ← hk, hm]
      change (π ^ (-(m + 1)) * π ^ (2 * m + 1)) x = (π ^ m) x
      rw [← zpow_add, show -(m + 1) + (2 * m + 1) = m by omega]
    exact hne y hy

/-- Every cycle of `π ∈ ncSymAnnularP p n` is disjoint from its `tau0 n`-negation. -/
theorem no_self_mirror_sameCycle_of_mem_ncSymAnnularP {p n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} (hπ : π ∈ ncSymAnnularP p n) (x : Fin n × Bool) :
    ¬ π.SameCycle x (tau0 n x) :=
  no_self_mirror_sameCycle_of_conj_of_no_fixpoint hπ.1.2.2 hπ.2.2 x

/-- Slice `NC_{u,v}^{T,p}(n)` of toroidal non-crossing annular permutations with respect to
`torusRefPerm u v` having `π⁻¹ u = v`, `p` cycles, and no `a < u` mapping under `π⁻¹` into
`[u, v]`. -/
@[expose] def ncTorusPermSlice (p n : ℕ) (u v : Fin n) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) | π ∈ ncSet (torusRefPerm u v) ∧ π⁻¹ u = v ∧
    TauCeti.orbitCount π = p ∧ ∀ a : Fin n, a < u → ¬ (u ≤ π⁻¹ a ∧ π⁻¹ a ≤ v)}

/-- Definitional equality for `ncTorusPermSlice`. -/
theorem ncTorusPermSlice_def (p n : ℕ) (u v : Fin n) :
    ncTorusPermSlice p n u v =
      {π : Equiv.Perm (Fin n) | π ∈ ncSet (torusRefPerm u v) ∧ π⁻¹ u = v ∧
        TauCeti.orbitCount π = p ∧ ∀ a : Fin n, a < u → ¬ (u ≤ π⁻¹ a ∧ π⁻¹ a ≤ v)} := rfl

/-- Membership characterization for `ncTorusPermSlice`. -/
@[simp, grind =] theorem mem_ncTorusPermSlice_iff {p n : ℕ} {u v : Fin n}
    {π : Equiv.Perm (Fin n)} :
    π ∈ ncTorusPermSlice p n u v ↔
      π ∈ ncSet (torusRefPerm u v) ∧ π⁻¹ u = v ∧ TauCeti.orbitCount π = p ∧
        ∀ a : Fin n, a < u → ¬ (u ≤ π⁻¹ a ∧ π⁻¹ a ≤ v) := Iff.rfl

/-- Decidability of membership in `ncTorusPermSlice p n u v`. -/
instance instDecidablePredMemNcTorusPermSlice (p n : ℕ) (u v : Fin n) :
    DecidablePred (· ∈ ncTorusPermSlice p n u v) := fun π ↦
  decidable_of_iff
    (π ∈ ncSet (torusRefPerm u v) ∧ π⁻¹ u = v ∧ computedOrbitCount π = p ∧
      ∀ a : Fin n, a < u → ¬ (u ≤ π⁻¹ a ∧ π⁻¹ a ≤ v))
    (by simp [computedOrbitCount_eq_orbitCount])

/-- Toroidal non-crossing annular permutations `NC^{T,p}(n)`: union of `ncTorusPermSlice p n u v`
over `u < v` with `(v : ℕ) + 1 < n` (`1 ≤ u < v < n` in 1-based indexing). -/
@[expose] def ncTorusPerm (p n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {π : Equiv.Perm (Fin n) |
    ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncTorusPermSlice p n u v}

/-- Definitional equality for `ncTorusPerm`. -/
theorem ncTorusPerm_def (p n : ℕ) :
    ncTorusPerm p n =
      {π : Equiv.Perm (Fin n) |
        ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncTorusPermSlice p n u v} := rfl

/-- Membership characterization for `ncTorusPerm`. -/
@[simp, grind =] theorem mem_ncTorusPerm_iff {p n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ ncTorusPerm p n ↔
      ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncTorusPermSlice p n u v := Iff.rfl

/-- Decidability of membership in `ncTorusPerm p n`. -/
instance instDecidablePredMemNcTorusPerm (p n : ℕ) :
    DecidablePred (· ∈ ncTorusPerm p n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin n, ∃ v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncTorusPermSlice p n u v)
    mem_ncTorusPerm_iff.symm

/-- Repaired slice `NC_{u,v}^{K,p}(n)` of Klein bottle non-crossing annular permutations with
respect to `kleinRefPerm u v`: `π ∈ NC^δ(kleinRefPerm u v)`, `tau0 n * π` fixed-point-free,
`orbitCount π = 2 * p`, `π⁻¹ (u, true) = (v, false)`, and `∀ a < u, (π⁻¹ (a, true)).2 = true`. -/
@[expose] def ncKleinPermSlice (p n : ℕ) (u v : Fin n) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) |
    π ∈ ncDeltaSet n (kleinRefPerm u v) ∧ (∀ x, (tau0 n * π) x ≠ x) ∧
      TauCeti.orbitCount π = 2 * p ∧ π⁻¹ (u, true) = (v, false) ∧
      ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true}

/-- Definitional equality for `ncKleinPermSlice`. -/
theorem ncKleinPermSlice_def (p n : ℕ) (u v : Fin n) :
    ncKleinPermSlice p n u v =
      {π : Equiv.Perm (Fin n × Bool) |
        π ∈ ncDeltaSet n (kleinRefPerm u v) ∧ (∀ x, (tau0 n * π) x ≠ x) ∧
          TauCeti.orbitCount π = 2 * p ∧ π⁻¹ (u, true) = (v, false) ∧
          ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true} := rfl

/-- Membership characterization for `ncKleinPermSlice`. -/
@[simp, grind =] theorem mem_ncKleinPermSlice_iff {p n : ℕ} {u v : Fin n}
    {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncKleinPermSlice p n u v ↔
      π ∈ ncDeltaSet n (kleinRefPerm u v) ∧ (∀ x, (tau0 n * π) x ≠ x) ∧
        TauCeti.orbitCount π = 2 * p ∧ π⁻¹ (u, true) = (v, false) ∧
        ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true := Iff.rfl

/-- Decidability of membership in `ncKleinPermSlice p n u v`. -/
instance instDecidablePredMemNcKleinPermSlice (p n : ℕ) (u v : Fin n) :
    DecidablePred (· ∈ ncKleinPermSlice p n u v) := fun π ↦
  decidable_of_iff
    (π ∈ ncDeltaSet n (kleinRefPerm u v) ∧ (∀ x, (tau0 n * π) x ≠ x) ∧
      computedOrbitCount π = 2 * p ∧ π⁻¹ (u, true) = (v, false) ∧
      ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true)
    (by simp [computedOrbitCount_eq_orbitCount])

/-- Uniqueness of the slice `(u, v)` for `π ∈ ncKleinPermSlice p n u v`. -/
theorem eq_of_mem_ncKleinPermSlice {p n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    {π : Equiv.Perm (Fin n × Bool)} (h₁ : π ∈ ncKleinPermSlice p n u₁ v₁)
    (h₂ : π ∈ ncKleinPermSlice p n u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨_, _, _, hπ₁, hno₁⟩ := mem_ncKleinPermSlice_iff.1 h₁
  obtain ⟨_, _, _, hπ₂, hno₂⟩ := mem_ncKleinPermSlice_iff.1 h₂
  have hu : u₁ = u₂ := by
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · have h := hno₂ u₁ hlt; rw [hπ₁] at h; simp at h
    · rfl
    · have h := hno₁ u₂ hgt; rw [hπ₂] at h; simp at h
  subst hu
  exact ⟨rfl, congrArg Prod.fst (hπ₁.symm.trans hπ₂)⟩

/-- Repaired Klein bottle non-crossing annular permutations `NC^{K,p}(n)`: the union
`⋃_{1 ≤ u < v ≤ n} NC_{u,v}^{K,p}(n)` over all `u < v` in `Fin n`. -/
@[expose] def ncKleinPerm (p n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) | ∃ u v : Fin n, u < v ∧ π ∈ ncKleinPermSlice p n u v}

/-- Definitional equality for `ncKleinPerm`. -/
theorem ncKleinPerm_def (p n : ℕ) :
    ncKleinPerm p n =
      {π : Equiv.Perm (Fin n × Bool) | ∃ u v : Fin n, u < v ∧ π ∈ ncKleinPermSlice p n u v} := rfl

/-- Membership characterization for `ncKleinPerm`. -/
@[simp, grind =] theorem mem_ncKleinPerm_iff {p n : ℕ} {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncKleinPerm p n ↔ ∃ u v : Fin n, u < v ∧ π ∈ ncKleinPermSlice p n u v := Iff.rfl

/-- Decidability of membership in `ncKleinPerm p n`. -/
instance instDecidablePredMemNcKleinPerm (p n : ℕ) :
    DecidablePred (· ∈ ncKleinPerm p n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin n, ∃ v : Fin n, u < v ∧ π ∈ ncKleinPermSlice p n u v)
    mem_ncKleinPerm_iff.symm

/-- Literal `NC^{K,p}(n)` from Definition 13 (`1 ≤ u < v < n`, `π (u, true) = (v, false)`, and
omitting `∀ x, (tau0 n * π) x ≠ x`). -/
@[expose] def ncKleinPermLiteral (p n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) |
    ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧
      π ∈ ncDeltaSet n (kleinRefPerm u v) ∧ TauCeti.orbitCount π = 2 * p ∧
      π (u, true) = (v, false) ∧ ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true}

/-- Membership characterization for `ncKleinPermLiteral`. -/
@[simp, grind =] theorem mem_ncKleinPermLiteral_iff {p n : ℕ} {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncKleinPermLiteral p n ↔
      ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧
        π ∈ ncDeltaSet n (kleinRefPerm u v) ∧ TauCeti.orbitCount π = 2 * p ∧
        π (u, true) = (v, false) ∧ ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true := Iff.rfl

/-- Decidability of membership in `ncKleinPermLiteral p n`. -/
instance instDecidablePredMemNcKleinPermLiteral (p n : ℕ) :
    DecidablePred (· ∈ ncKleinPermLiteral p n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin n, ∃ v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧
      π ∈ ncDeltaSet n (kleinRefPerm u v) ∧ computedOrbitCount π = 2 * p ∧
      π (u, true) = (v, false) ∧ ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true)
    (by simp [computedOrbitCount_eq_orbitCount])

/-- Upper-bound-only literal `NC^{K,p}(n)` (`1 ≤ u < v < n`, keeping `π⁻¹ (u, true) = (v, false)`
and `∀ x, (tau0 n * π) x ≠ x`). -/
@[expose] def ncKleinPermNoFixpointUpperLiteral (p n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) |
    ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncKleinPermSlice p n u v}

/-- Membership characterization for `ncKleinPermNoFixpointUpperLiteral`. -/
@[simp, grind =] theorem mem_ncKleinPermNoFixpointUpperLiteral_iff {p n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncKleinPermNoFixpointUpperLiteral p n ↔
      ∃ u v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncKleinPermSlice p n u v := Iff.rfl

/-- Decidability of membership in `ncKleinPermNoFixpointUpperLiteral p n`. -/
instance instDecidablePredMemNcKleinPermNoFixpointUpperLiteral (p n : ℕ) :
    DecidablePred (· ∈ ncKleinPermNoFixpointUpperLiteral p n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin n, ∃ v : Fin n, u < v ∧ (v : ℕ) + 1 < n ∧ π ∈ ncKleinPermSlice p n u v)
    mem_ncKleinPermNoFixpointUpperLiteral_iff.symm

/-- Fixed-point-omitted variant of `NC^{K,p}(n)` (`1 ≤ u < v ≤ n` and `π⁻¹ (u, true) = (v, false)`,
omitting `∀ x, (tau0 n * π) x ≠ x`). -/
@[expose] def ncKleinPermWithoutNoFixpoint (p n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) |
    ∃ u v : Fin n, u < v ∧ π ∈ ncDeltaSet n (kleinRefPerm u v) ∧
      TauCeti.orbitCount π = 2 * p ∧ π⁻¹ (u, true) = (v, false) ∧
      ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true}

/-- Membership characterization for `ncKleinPermWithoutNoFixpoint`. -/
@[simp, grind =] theorem mem_ncKleinPermWithoutNoFixpoint_iff {p n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncKleinPermWithoutNoFixpoint p n ↔
      ∃ u v : Fin n, u < v ∧ π ∈ ncDeltaSet n (kleinRefPerm u v) ∧
        TauCeti.orbitCount π = 2 * p ∧ π⁻¹ (u, true) = (v, false) ∧
        ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true := Iff.rfl

/-- Decidability of membership in `ncKleinPermWithoutNoFixpoint p n`. -/
instance instDecidablePredMemNcKleinPermWithoutNoFixpoint (p n : ℕ) :
    DecidablePred (· ∈ ncKleinPermWithoutNoFixpoint p n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin n, ∃ v : Fin n, u < v ∧ π ∈ ncDeltaSet n (kleinRefPerm u v) ∧
      computedOrbitCount π = 2 * p ∧ π⁻¹ (u, true) = (v, false) ∧
      ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true)
    (by simp [computedOrbitCount_eq_orbitCount])

end Definition13

/-! ### Section 3.2 Minimal-Odd-Cut Parity Lemmas -/

section MinimalOddCut

private theorem card_even_eq_card_odd_lt {n : ℕ} {u : Fin (2 * n)} (hu : Even u.1) :
    ((Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ x < u ∧ Even x.1).card =
      ((Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ x < u ∧ Odd x.1).card := by
  refine Finset.card_bij
    (fun x hx ↦ ⟨x.1 + 1, by
      have hxu : x.1 < u.1 := (Finset.mem_filter.1 hx).2.1
      have hu_lt := u.isLt; omega⟩)
    (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun y hy ↦ ?_)
  · rcases Finset.mem_filter.1 hx with ⟨_, hxu, hevx⟩
    have hxu' : x.1 < u.1 := hxu
    have hne : x.1 + 1 ≠ u.1 := fun heq ↦ by
      have : Odd (x.1 + 1) := hevx.add_one
      rw [heq] at this; exact Nat.not_odd_iff_even.2 hu this
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      show (⟨x.1 + 1, by have := u.isLt; omega⟩ : Fin (2 * n)) < u by change x.1 + 1 < u.1; omega,
      hevx.add_one⟩
  · rcases Finset.mem_filter.1 hy with ⟨_, hyu, hoddy⟩
    have hy0 : 0 < y.1 := by
      rcases Nat.eq_zero_or_pos y.1 with h0 | hpos
      · rw [h0] at hoddy; exact absurd hoddy (by decide)
      · exact hpos
    refine ⟨⟨y.1 - 1, by have := y.isLt; omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      show (⟨y.1 - 1, _⟩ : Fin (2 * n)) < u by change y.1 - 1 < u.1; have : y.1 < u.1 := hyu; omega,
      ?_⟩, Fin.ext (by dsimp; omega)⟩
    rcases hoddy with ⟨r, hr⟩
    exact ⟨r, by dsimp; omega⟩

private theorem even_to_odd_of_odd_to_even {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1) (a : Fin (2 * n)) (ha : Even a.1) :
    Odd (π a).1 := by
  by_contra hnot
  have hevπ : Even (π a).1 := Nat.not_odd_iff_even.1 hnot
  let sO := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Odd x.1
  let sE := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Even x.1
  have hcardO : sO.card = n := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (oddFinEquiv n)).symm.trans (Fintype.card_fin n)
  have hcardE : sE.card = n := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (evenFinEquiv n)).symm.trans (Fintype.card_fin n)
  have hsub : sO.image π ⊆ sE := fun y hy ↦ by
    rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hodd z (Finset.mem_filter.1 hz).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ π.injective, hcardO, hcardE])
  have hmem : π a ∈ sO.image π := by rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hevπ⟩
  rcases Finset.mem_image.1 hmem with ⟨z, hz, hza⟩
  rw [← π.injective hza] at ha
  exact Nat.not_even_iff_odd.2 (Finset.mem_filter.1 hz).2 ha

private theorem card_odd_lt_even_of_interval {n : ℕ} {a b a' : Fin (2 * n)}
    (ha : Odd a.1) (hb : Even b.1) (haa' : a < a') (ha'b : a' < b) (ha' : Odd a'.1) :
    ((Finset.univ : Finset (Fin (2 * n))).filter
        fun x ↦ a < x ∧ x < b ∧ x ≠ a' ∧ Odd x.1).card <
      ((Finset.univ : Finset (Fin (2 * n))).filter
        fun x ↦ a < x ∧ x < b ∧ x ≠ a' ∧ Even x.1).card := by
  let sOddFull := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ a < x ∧ x < b ∧ Odd x.1
  let sEvenFull := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ a < x ∧ x < b ∧ Even x.1
  have hbij : sOddFull.card = sEvenFull.card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x.1 - 1, by have := x.isLt; omega⟩)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_)
    · rcases Finset.mem_filter.1 hx with ⟨_, hax, hxb, hoddx⟩
      have hax' : a.1 < x.1 := hax
      have hne : a.1 ≠ x.1 - 1 := fun heq ↦ by
        have h1 : x.1 = a.1 + 1 := by omega
        rw [h1] at hoddx; exact Nat.not_odd_iff_even.2 ha.add_one hoddx
      have hevx : Even (x.1 - 1) := by
        rcases hoddx with ⟨r, hr⟩; exact ⟨r, by omega⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        show a < ⟨x.1 - 1, _⟩ by change a.1 < x.1 - 1; omega,
        show (⟨x.1 - 1, _⟩ : Fin (2 * n)) < b by
          change x.1 - 1 < b.1; have : x.1 < b.1 := hxb; omega,
        hevx⟩
    · rcases Finset.mem_filter.1 hx₁ with ⟨_, _, _, hoddx₁⟩
      rcases Finset.mem_filter.1 hx₂ with ⟨_, _, _, hoddx₂⟩
      have h1 : 0 < x₁.1 := by rcases hoddx₁ with ⟨r, hr⟩; omega
      have h2 : 0 < x₂.1 := by rcases hoddx₂ with ⟨r, hr⟩; omega
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
    · rcases Finset.mem_filter.1 hy with ⟨_, hay, hyb, hevy⟩
      have hay' : a.1 < y.1 := hay
      have hyb' : y.1 < b.1 := hyb
      have hne : y.1 + 1 ≠ b.1 := fun heq ↦ by
        have : Odd (y.1 + 1) := hevy.add_one
        rw [heq] at this; exact Nat.not_odd_iff_even.2 hb this
      refine ⟨⟨y.1 + 1, by have := b.isLt; omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        show a < ⟨y.1 + 1, _⟩ by change a.1 < y.1 + 1; omega,
        show (⟨y.1 + 1, _⟩ : Fin (2 * n)) < b by change y.1 + 1 < b.1; omega,
        hevy.add_one⟩, Fin.ext (by simp)⟩
  let sOdd := (Finset.univ : Finset (Fin (2 * n))).filter
    fun x ↦ a < x ∧ x < b ∧ x ≠ a' ∧ Odd x.1
  let sEven := (Finset.univ : Finset (Fin (2 * n))).filter
    fun x ↦ a < x ∧ x < b ∧ x ≠ a' ∧ Even x.1
  have hsEven : sEven = sEvenFull := by
    ext x; simp only [sEven, sEvenFull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun heq ↦ Nat.not_odd_iff_even.2 h3 (heq ▸ ha'), h3⟩⟩
  have hsOdd : insert a' sOdd = sOddFull := by
    ext x; simp only [Finset.mem_insert, sOdd, sOddFull, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | ⟨h1, h2, _, h3⟩) <;> [exact ⟨haa', ha'b, ha'⟩; exact ⟨h1, h2, h3⟩]
    · rintro ⟨h1, h2, h3⟩; by_cases hx : x = a' <;> [exact Or.inl hx; exact Or.inr ⟨h1, h2, hx, h3⟩]
  have ha'nmem : a' ∉ sOdd := fun h ↦ (Finset.mem_filter.1 h).2.2.2.1 rfl
  have hcard : sOdd.card + 1 = sOddFull.card := by
    rw [← hsOdd, Finset.card_insert_of_notMem ha'nmem]
  change sOdd.card < sEven.card
  rw [hsEven, ← hbij]; omega

private theorem card_even_lt_odd_of_interval {n : ℕ} {a b a' : Fin (2 * n)}
    (ha : Even a.1) (hb : Odd b.1) (haa' : a < a') (ha'b : a' < b) (ha' : Even a'.1) :
    ((Finset.univ : Finset (Fin (2 * n))).filter
        fun x ↦ a < x ∧ x < b ∧ x ≠ a' ∧ Even x.1).card <
      ((Finset.univ : Finset (Fin (2 * n))).filter
        fun x ↦ a < x ∧ x < b ∧ x ≠ a' ∧ Odd x.1).card := by
  let sOddFull := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ a < x ∧ x < b ∧ Odd x.1
  let sEvenFull := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ a < x ∧ x < b ∧ Even x.1
  have hbij : sEvenFull.card = sOddFull.card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x.1 - 1, by have := x.isLt; omega⟩)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_)
    · rcases Finset.mem_filter.1 hx with ⟨_, hax, hxb, hevx⟩
      have hax' : a.1 < x.1 := hax
      have hne : a.1 ≠ x.1 - 1 := fun heq ↦ by
        have h1 : x.1 = a.1 + 1 := by omega
        rw [h1] at hevx; exact Nat.not_even_iff_odd.2 ha.add_one hevx
      have hoddx : Odd (x.1 - 1) := by
        rcases hevx with ⟨r, hr⟩
        have hr0 : 0 < r := by omega
        exact ⟨r - 1, by omega⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        show a < ⟨x.1 - 1, _⟩ by change a.1 < x.1 - 1; omega,
        show (⟨x.1 - 1, _⟩ : Fin (2 * n)) < b by
          change x.1 - 1 < b.1; have : x.1 < b.1 := hxb; omega,
        hoddx⟩
    · rcases Finset.mem_filter.1 hx₁ with ⟨_, hax₁, _, _⟩
      rcases Finset.mem_filter.1 hx₂ with ⟨_, hax₂, _, _⟩
      have hv := congrArg Fin.val h; dsimp at hv
      have h1 : 0 < x₁.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hax₁
      have h2 : 0 < x₂.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hax₂
      exact Fin.ext (by omega)
    · rcases Finset.mem_filter.1 hy with ⟨_, hay, hyb, hoddy⟩
      have hay' : a.1 < y.1 := hay
      have hyb' : y.1 < b.1 := hyb
      have hne : y.1 + 1 ≠ b.1 := fun heq ↦ by
        have : Even (y.1 + 1) := by
          rcases hoddy with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
        rw [heq] at this; exact Nat.not_even_iff_odd.2 hb this
      have hevy : Even (y.1 + 1) := by rcases hoddy with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
      refine ⟨⟨y.1 + 1, by have := b.isLt; omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        show a < ⟨y.1 + 1, _⟩ by change a.1 < y.1 + 1; omega,
        show (⟨y.1 + 1, _⟩ : Fin (2 * n)) < b by change y.1 + 1 < b.1; omega,
        hevy⟩, Fin.ext (by simp)⟩
  let sEven := (Finset.univ : Finset (Fin (2 * n))).filter
    fun x ↦ a < x ∧ x < b ∧ x ≠ a' ∧ Even x.1
  let sOdd := (Finset.univ : Finset (Fin (2 * n))).filter
    fun x ↦ a < x ∧ x < b ∧ x ≠ a' ∧ Odd x.1
  have hsOdd : sOdd = sOddFull := by
    ext x; simp only [sOdd, sOddFull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, _, h3⟩ ↦ ⟨h1, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun heq ↦ Nat.not_even_iff_odd.2 h3 (heq ▸ ha'), h3⟩⟩
  have hsEven : insert a' sEven = sEvenFull := by
    ext x; simp only [Finset.mem_insert, sEven, sEvenFull, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | ⟨h1, h2, _, h3⟩) <;> [exact ⟨haa', ha'b, ha'⟩; exact ⟨h1, h2, h3⟩]
    · rintro ⟨h1, h2, h3⟩; by_cases hx : x = a' <;> [exact Or.inl hx; exact Or.inr ⟨h1, h2, hx, h3⟩]
  have ha'nmem : a' ∉ sEven := fun h ↦ (Finset.mem_filter.1 h).2.2.2.1 rfl
  have hcard : sEven.card + 1 = sEvenFull.card := by
    rw [← hsEven, Finset.card_insert_of_notMem ha'nmem]
  change sEven.card < sOdd.card
  rw [hsOdd, ← hbij]; omega

private theorem bipartite_crossing_exists_aux {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hpm : TauCeti.IsPerfectMatching π)
    (hnot_nc : ¬ IsNoncrossingWrt π (finRotate (2 * n))) (hn : 2 * n ≠ 0) :
    ∃ a u' b b' : Fin (2 * n),
      a < u' ∧ u' < b ∧ b < b' ∧ π a = b ∧ π u' = b' ∧
      ∀ x y : Fin (2 * n), x < a → x < y → π x = y → ¬ (x < a ∧ a < y ∧ y < b) := by
  classical
  let C := (Finset.univ : Finset (Fin (2 * n))).filter fun a ↦
    ∃ u' b' : Fin (2 * n), a < u' ∧ u' < π a ∧ π a < b' ∧ π u' = b'
  have hC : C.Nonempty := by
    obtain ⟨u₀, u₀', v₀, v₀', hu₀, hu₀', hv₀, hπu₀, hπu₀'⟩ :=
      (not_isNoncrossingWrt_finRotate_iff hn hpm).1 hnot_nc
    exact ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨u₀', v₀', hu₀, hπu₀.symm ▸ hu₀', hπu₀.symm ▸ hv₀, hπu₀'⟩⟩⟩
  let a := C.min' hC
  obtain ⟨u', b', hau', hu'b, hbb', hπu'⟩ := (Finset.mem_filter.1 (C.min'_mem hC)).2
  refine ⟨a, u', π a, b', hau', hu'b, hbb', rfl, hπu', fun x y hxa _ hπx hcr ↦ ?_⟩
  have hxC : x ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _,
    ⟨a, π a, hcr.1, hπx.symm ▸ hcr.2.1, hπx.symm ▸ hcr.2.2, rfl⟩⟩
  exact not_le_of_gt hxa (C.min'_le x hxC)

private theorem exists_even_crossing_lt_core {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hpm : TauCeti.IsPerfectMatching π) (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1)
    (hnot_nc : ¬ IsNoncrossingWrt π (finRotate (2 * n))) (hn : 2 * n ≠ 0) :
    ∃ u : Fin (2 * n), Even u.1 ∧ u < π u ∧
      ((∃ a, u < a ∧ a < π u ∧ π u < π a) ∨ ∃ a, a < u ∧ u < π a ∧ π a < π u) := by
  have heven := even_to_odd_of_odd_to_even hodd
  obtain ⟨a, u', b, b', hau', hu'b, hbb', rfl, hπu', hmin⟩ :=
    bipartite_crossing_exists_aux hpm hnot_nc hn
  by_cases ha_ev : Even a.1
  · exact ⟨a, ha_ev, hau'.trans hu'b, Or.inl ⟨u', hau', hu'b, hπu'.symm ▸ hbb'⟩⟩
  · by_cases hu'_ev : Even u'.1
    · exact ⟨u', hu'_ev, hu'b.trans (hπu'.symm ▸ hbb'), Or.inr ⟨a, hau', hu'b, hπu'.symm ▸ hbb'⟩⟩
    · have ha_odd : Odd a.1 := Nat.not_even_iff_odd.1 ha_ev
      have hu'_odd : Odd u'.1 := Nat.not_even_iff_odd.1 hu'_ev
      have hb_ev : Even (π a).1 := hodd a ha_odd
      let sE := (Finset.univ : Finset (Fin (2 * n))).filter
        fun x ↦ a < x ∧ x < π a ∧ x ≠ u' ∧ Even x.1
      let sO := (Finset.univ : Finset (Fin (2 * n))).filter
        fun x ↦ a < x ∧ x < π a ∧ x ≠ u' ∧ Odd x.1
      have hcard := card_odd_lt_even_of_interval ha_odd hb_ev hau' hu'b hu'_odd
      have hnot_sub : ¬ (sE.image π ⊆ sO) := fun hsub ↦ by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ π.injective] at hle
        exact not_le_of_gt hcard hle
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨y, hy, hyO⟩
      rcases Finset.mem_image.1 hy with ⟨c, hc, rfl⟩
      rcases Finset.mem_filter.1 hc with ⟨_, hac, hcb, hcu', hevc⟩
      have hoddπc : Odd (π c).1 := heven c hevc
      have hπc_ne_a : π c ≠ a := fun h ↦ by
        have := congrArg π h; rw [hpm.apply_apply] at this; exact hcb.ne this
      have hπc_ne_b : π c ≠ π a := fun h ↦ hac.ne' (π.injective h)
      have hπc_ne_u' : π c ≠ u' := fun h ↦ by
        have := congrArg π h; rw [hpm.apply_apply, hπu'] at this; exact (hcb.trans hbb').ne this
      have hπc_nlt_a : ¬ π c < a := fun hlt ↦
        hmin (π c) c hlt (hlt.trans hac) (hpm.apply_apply c) ⟨hlt, hac, hcb⟩
      have hb_lt_πc : π a < π c := by
        by_contra hle
        have hlt_b : π c < π a := lt_of_le_of_ne (not_lt.1 hle) hπc_ne_b
        have ha_lt_πc : a < π c := lt_of_le_of_ne (not_lt.1 hπc_nlt_a) hπc_ne_a.symm
        exact hyO (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha_lt_πc, hlt_b, hπc_ne_u', hoddπc⟩)
      exact ⟨c, hevc, hcb.trans hb_lt_πc, Or.inr ⟨a, hac, hcb, hb_lt_πc⟩⟩

/-- **Section 3.2 orientable minimal-odd-cut parity lemma (`AnnularPairings.tex`, lines 1063–1065,
1-based odd = 0-based `Even`)**: for `π ∈ bipartiteOrientableRibbonGraphs 1 p n` (`ã_{1,p}(n)`),
there exists a minimal 1-based odd (`Even u.1` in `Fin (2 * n)`) index `u` such that `u < π u`,
`(u, π u)` crosses some chord, `(π u).1 + 1 < 2 * n`, and no `y < u` with `Even y.1` maps into
`[u, π u]`. -/
theorem exists_min_even_crossing_lt_of_mem_bipartiteOrientable {p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n))} (hπ : π ∈ bipartiteOrientableRibbonGraphs 1 p n) :
    ∃ u : Fin (2 * n), Even u.1 ∧ u < π u ∧ (π u : ℕ) + 1 < 2 * n ∧
      ((∃ a, u < a ∧ a < π u ∧ π u < π a) ∨ ∃ a, a < u ∧ u < π a ∧ π a < π u) ∧
      ∀ y : Fin (2 * n), Even y.1 → y < u → ¬ (u ≤ π y ∧ π y ≤ π u) := by
  classical
  have hmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 hπ
  have hpos := (pos_and_even_of_mem_orientableRibbonGraphs hmem.1).1
  have hpm := hmem.1.1
  have hodd := hmem.2.1
  have hnot_nc : ¬ IsNoncrossingWrt π (finRotate (2 * n)) := fun hnc ↦ by
    have heul := (isNoncrossingWrt_iff π (finRotate (2 * n))).1 hnc |>.2
    have hrot : TauCeti.orbitCount (finRotate (2 * n)) = 1 := by
      simp [TauCeti.orbitCount_finRotate, hpos.ne']
    have horb : 2 * TauCeti.orbitCount π = 2 * n := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using hpm.two_mul_orbitCount
    have hcnt := hmem.1.2
    rw [Nat.mul_div_right _ two_pos] at hcnt
    rw [Fintype.card_fin, hrot] at heul
    omega
  let S := (Finset.univ : Finset (Fin (2 * n))).filter fun u ↦
    Even u.1 ∧ u < π u ∧
      ((∃ a, u < a ∧ a < π u ∧ π u < π a) ∨ ∃ a, a < u ∧ u < π a ∧ π a < π u)
  have hS : S.Nonempty := by
    obtain ⟨u₀, hu₀, hlt, hcr⟩ := exists_even_crossing_lt_core hpm hodd hnot_nc hpos.ne'
    exact ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀, hlt, hcr⟩⟩
  let u := S.min' hS
  obtain ⟨hu_ev, hu_lt, hcr⟩ := (Finset.mem_filter.1 (S.min'_mem hS)).2
  have hmin : ∀ y : Fin (2 * n), Even y.1 → y < u → ¬ (u ≤ π y ∧ π y ≤ π u) := by
    intro y hy_ev hy_lt ⟨huy, hyu⟩
    have hπy_ne_u : π y ≠ u := fun h ↦ by
      have := congrArg π h; rw [hpm.apply_apply] at this; exact (this ▸ hu_lt).not_ge hy_lt.le
    have hπy_ne_πu : π y ≠ π u := fun h ↦ hy_lt.ne (π.injective h)
    have hyS : y ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy_ev,
      hy_lt.trans (lt_of_le_of_ne huy hπy_ne_u.symm),
      Or.inl ⟨u, hy_lt, lt_of_le_of_ne huy hπy_ne_u.symm, lt_of_le_of_ne hyu hπy_ne_πu⟩⟩
    exact not_le_of_gt hy_lt (S.min'_le y hyS)
  have hv_lt : (π u : ℕ) + 1 < 2 * n := by
    by_contra hge
    have hv_eq : (π u : ℕ) = 2 * n - 1 := by have := (π u).isLt; omega
    have hcross_lt : ∃ a, a < u ∧ u < π a ∧ π a < π u := by
      rcases hcr with ⟨a, _, _, hπa⟩ | h
      · exfalso; have hlt : (π u : ℕ) < (π a : ℕ) := hπa; have := (π a).isLt; omega
      · exact h
    let T := (Finset.univ : Finset (Fin (2 * n))).filter fun y ↦ y < u ∧ u < π y
    let L := (Finset.univ : Finset (Fin (2 * n))).filter fun y ↦ y < u
    have hT_ne : T.Nonempty := by
      rcases hcross_lt with ⟨a, ha1, ha2, _⟩
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha1, ha2⟩⟩
    have hT_odd : ∀ y ∈ T, Odd y.1 := fun y hy ↦ by
      rcases Finset.mem_filter.1 hy with ⟨_, hyu, huπy⟩
      by_contra hnot_odd
      have hy_ev : Even y.1 := Nat.not_odd_iff_even.1 hnot_odd
      exact hmin y hy_ev hyu ⟨huπy.le, by
        change (π y : ℕ) ≤ (π u : ℕ); have := (π y).isLt; omega⟩
    let R := (Finset.univ : Finset (Fin (2 * n))).filter fun y ↦ y < u ∧ π y < u
    have hR_maps : ∀ y ∈ R, π y ∈ R := fun y hy ↦ by
      rcases Finset.mem_filter.1 hy with ⟨_, hyu, hπyu⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hπyu, by rw [hpm.apply_apply]; exact hyu⟩
    have hdisj : Disjoint T R := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦
      not_lt_of_gt h1.2 h2.2
    have hunion : T ∪ R = L := by
      ext y; simp only [T, R, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hyu
        rcases lt_trichotomy (π y) u with hlt | heq | hgt
        · exact Or.inr ⟨hyu, hlt⟩
        · exfalso
          have h1 : y = π u := by rw [← hpm.apply_apply y, heq]
          have h2 : (π u : ℕ) < u.1 := h1 ▸ hyu
          have h3 : u.1 < (π u : ℕ) := hu_lt
          omega
        · exact Or.inl ⟨hyu, hgt⟩
    have hR_bij : (R.filter fun y ↦ Even y.1).card = (R.filter fun y ↦ Odd y.1).card := by
      refine Finset.card_bij (fun y _ ↦ π y) (fun y hy ↦ ?_)
        (fun _ _ _ _ h ↦ π.injective h) (fun z hz ↦ ?_)
      · rcases Finset.mem_filter.1 hy with ⟨hyR, hevy⟩
        exact Finset.mem_filter.2 ⟨hR_maps y hyR, even_to_odd_of_odd_to_even hodd y hevy⟩
      · rcases Finset.mem_filter.1 hz with ⟨hzR, hoddz⟩
        exact ⟨π z, Finset.mem_filter.2 ⟨hR_maps z hzR, hodd z hoddz⟩, hpm.apply_apply z⟩
    have hL_eq : (L.filter fun y ↦ Even y.1).card = (L.filter fun y ↦ Odd y.1).card := by
      simp only [L, Finset.filter_filter]
      exact card_even_eq_card_odd_lt hu_ev
    have hsplitE : (L.filter fun y ↦ Even y.1).card =
        (T.filter fun y ↦ Even y.1).card + (R.filter fun y ↦ Even y.1).card := by
      rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter hdisj
    have hsplitO : (L.filter fun y ↦ Odd y.1).card =
        (T.filter fun y ↦ Odd y.1).card + (R.filter fun y ↦ Odd y.1).card := by
      rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint]
      exact Finset.disjoint_filter_filter hdisj
    have hTE_empty : (T.filter fun y ↦ Even y.1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rcases Finset.mem_filter.1 hy with ⟨hyT, hevy⟩
      exact Nat.not_odd_iff_even.2 hevy (hT_odd y hyT)
    have hTO_eq : (T.filter fun y ↦ Odd y.1) = T :=
      Finset.filter_true_of_mem hT_odd
    rw [hTE_empty, Finset.card_empty, zero_add] at hsplitE
    rw [hTO_eq] at hsplitO
    have hT_card_pos : 0 < T.card := Finset.card_pos.2 hT_ne
    omega
  exact ⟨u, hu_ev, hu_lt, hv_lt, hcr, hmin⟩

/-- **Section 3.2 orientable odd-cut lemma (`Even u.1` = 1-based odd)**: existence form of
`exists_min_even_crossing_lt_of_mem_bipartiteOrientable`. -/
theorem exists_even_crossing_lt_of_mem_bipartiteOrientable {p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n))} (hπ : π ∈ bipartiteOrientableRibbonGraphs 1 p n) :
    ∃ u : Fin (2 * n), Even u.1 ∧ u < π u ∧
      ((∃ a, u < a ∧ a < π u ∧ π u < π a) ∨ ∃ a, a < u ∧ u < π a ∧ π a < π u) := by
  obtain ⟨u, hev, hlt, _, hcr, _⟩ := exists_min_even_crossing_lt_of_mem_bipartiteOrientable hπ
  exact ⟨u, hev, hlt, hcr⟩

/-- **Section 3.2 orientable odd-cut lemma (0-based `Odd u.1` = 1-based even)**: symmetric parity
argument on `Fin (2 * n)` producing an `Odd u.1` crossing chord `(u, π u)` with `u < π u`. -/
theorem exists_odd_crossing_lt_of_mem_bipartiteOrientable {p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n))} (hπ : π ∈ bipartiteOrientableRibbonGraphs 1 p n) :
    ∃ u : Fin (2 * n), Odd u.1 ∧ u < π u ∧
      ((∃ a, u < a ∧ a < π u ∧ π u < π a) ∨ ∃ a, a < u ∧ u < π a ∧ π a < π u) := by
  have hmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 hπ
  have hpos := (pos_and_even_of_mem_orientableRibbonGraphs hmem.1).1
  have hpm := hmem.1.1
  have hodd := hmem.2.1
  have hnot_nc : ¬ IsNoncrossingWrt π (finRotate (2 * n)) := fun hnc ↦ by
    have heul := (isNoncrossingWrt_iff π (finRotate (2 * n))).1 hnc |>.2
    have hrot : TauCeti.orbitCount (finRotate (2 * n)) = 1 := by
      simp [TauCeti.orbitCount_finRotate, hpos.ne']
    have hcnt := hmem.1.2
    rw [Nat.mul_div_right _ two_pos] at hcnt
    have horb : 2 * TauCeti.orbitCount π = 2 * n := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using hpm.two_mul_orbitCount
    rw [Fintype.card_fin, hrot] at heul; omega
  have heven := even_to_odd_of_odd_to_even hodd
  obtain ⟨a, u', b, b', hau', hu'b, hbb', rfl, hπu', hmin⟩ :=
    bipartite_crossing_exists_aux hpm hnot_nc hpos.ne'
  by_cases ha_odd : Odd a.1
  · exact ⟨a, ha_odd, hau'.trans hu'b, Or.inl ⟨u', hau', hu'b, hπu'.symm ▸ hbb'⟩⟩
  · by_cases hu'_odd : Odd u'.1
    · exact ⟨u', hu'_odd, hu'b.trans (hπu'.symm ▸ hbb'), Or.inr ⟨a, hau', hu'b, hπu'.symm ▸ hbb'⟩⟩
    · have ha_ev : Even a.1 := Nat.not_odd_iff_even.1 ha_odd
      have hu'_ev : Even u'.1 := Nat.not_odd_iff_even.1 hu'_odd
      have hb_odd : Odd (π a).1 := heven a ha_ev
      let sE := (Finset.univ : Finset (Fin (2 * n))).filter
        fun x ↦ a < x ∧ x < π a ∧ x ≠ u' ∧ Even x.1
      let sO := (Finset.univ : Finset (Fin (2 * n))).filter
        fun x ↦ a < x ∧ x < π a ∧ x ≠ u' ∧ Odd x.1
      have hcard := card_even_lt_odd_of_interval ha_ev hb_odd hau' hu'b hu'_ev
      have hnot_sub : ¬ (sO.image π ⊆ sE) := fun hsub ↦ by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ π.injective] at hle
        exact not_le_of_gt hcard hle
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨y, hy, hyE⟩
      rcases Finset.mem_image.1 hy with ⟨c, hc, rfl⟩
      rcases Finset.mem_filter.1 hc with ⟨_, hac, hcb, hcu', hoddc⟩
      have hevπc : Even (π c).1 := hodd c hoddc
      have hπc_ne_a : π c ≠ a := fun h ↦ by
        have := congrArg π h; rw [hpm.apply_apply] at this; exact hcb.ne this
      have hπc_ne_b : π c ≠ π a := fun h ↦ hac.ne' (π.injective h)
      have hπc_ne_u' : π c ≠ u' := fun h ↦ by
        have := congrArg π h; rw [hpm.apply_apply, hπu'] at this; exact (hcb.trans hbb').ne this
      have hπc_nlt_a : ¬ π c < a := fun hlt ↦
        hmin (π c) c hlt (hlt.trans hac) (hpm.apply_apply c) ⟨hlt, hac, hcb⟩
      have hb_lt_πc : π a < π c := by
        by_contra hle
        have hlt_b : π c < π a := lt_of_le_of_ne (not_lt.1 hle) hπc_ne_b
        have ha_lt_πc : a < π c := lt_of_le_of_ne (not_lt.1 hπc_nlt_a) hπc_ne_a.symm
        exact hyE (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha_lt_πc, hlt_b, hπc_ne_u', hevπc⟩)
      exact ⟨c, hoddc, hcb.trans hb_lt_πc, Or.inr ⟨a, hac, hcb, hb_lt_πc⟩⟩

private theorem bipartite_nonorientable_pos_parity_aux {n : ℕ}
    {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)}
    (hpm : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 (2 * n) * τ₁ = τ₁ * tau0 (2 * n))
    (htw : ∃ a : Fin (2 * n), (τ₁ (a, true)).2 = true)
    (P : Fin (2 * n) → Prop) [DecidablePred P]
    (hcardP : ((Finset.univ : Finset (Fin (2 * n))).filter P).card = n)
    (hcardNP : ((Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ ¬ P x).card = n)
    (hflip : ∀ x : Fin (2 * n), (τ₁ (x, true)).2 = false →
      (P x → ¬ P (τ₁ (x, true)).1) ∧ (¬ P x → P (τ₁ (x, true)).1)) :
    ∃ u : Fin (2 * n), P u ∧ (τ₁ (u, true)).2 = true := by
  by_contra hno
  push Not at hno
  have hfalse : ∀ u : Fin (2 * n), P u → (τ₁ (u, true)).2 = false := fun u hu ↦ by
    cases hb : (τ₁ (u, true)).2 <;> [rfl; exact absurd hb (hno u hu)]
  let sP := (Finset.univ : Finset (Fin (2 * n))).filter P
  let sNP := (Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ ¬ P x
  let f : Fin (2 * n) → Fin (2 * n) := fun u ↦ (τ₁ (u, true)).1
  have hinj : ∀ u₁ ∈ sP, ∀ u₂ ∈ sP, f u₁ = f u₂ → u₁ = u₂ := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have h1 := hfalse u₁ (Finset.mem_filter.1 hu₁).2
    have h2 := hfalse u₂ (Finset.mem_filter.1 hu₂).2
    have hτ : τ₁ (u₁, true) = τ₁ (u₂, true) := Prod.ext heq (h1.trans h2.symm)
    exact congrArg Prod.fst (τ₁.injective hτ)
  have hsub : sP.image f ⊆ sNP := fun v hv ↦ by
    rcases Finset.mem_image.1 hv with ⟨u, hu, rfl⟩
    have huP := (Finset.mem_filter.1 hu).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hflip u (hfalse u huP)).1 huP⟩
  have himg_card : (sP.image f).card = n := by
    rw [Finset.card_image_of_injOn hinj, hcardP]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [himg_card, hcardNP])
  obtain ⟨a, ha⟩ := htw
  by_cases haP : P a
  · have hb := hfalse a haP; rw [ha] at hb; simp at hb
  · have ha_mem : a ∈ sP.image f := by
      rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, haP⟩
    rcases Finset.mem_image.1 ha_mem with ⟨u, hu, hfu⟩
    have huP := (Finset.mem_filter.1 hu).2
    have hτu : τ₁ (u, true) = (a, false) := Prod.ext hfu (hfalse u huP)
    have hτa : τ₁ (a, false) = (u, true) := by rw [← hτu, hpm.apply_apply]
    have hca := DFunLike.congr_fun hcomm (a, true)
    simp only [Equiv.Perm.mul_apply, tau0_apply, Bool.not_true, hτa] at hca
    have hsnd := congrArg Prod.snd hca.symm
    rw [ha] at hsnd; simp at hsnd

/-- **Section 3.2 non-orientable minimal-odd-cut parity lemma (`AnnularPairings.tex`, line 1117,
1-based odd = 0-based `Even`)**: every `τ₁ ∈ bipartiteNonorientableRibbonGraphs k p n`
(`b̃_{k,p}(n)`) maps at least one 1-based odd positive label (`Even u.1` in `Fin (2 * n)`) to a
positive label (`(τ₁ (u, true)).2 = true`). -/
theorem exists_even_pos_of_mem_bipartiteNonorientable {k p n : ℕ}
    {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)}
    (hτ₁ : τ₁ ∈ bipartiteNonorientableRibbonGraphs k p n) :
    ∃ u : Fin (2 * n), Even u.1 ∧ (τ₁ (u, true)).2 = true := by
  have hmem := (mem_bipartiteNonorientableRibbonGraphs_iff).1 hτ₁
  have hB := hmem.2.1
  have hW : ∀ x, isPosWhite n x → isPosWhite n (τ₁ x) := fun x hx ↦ by
    by_contra hnot
    have h1 : isPosBlack n (τ₁ x) := by simpa [isPosWhite_iff] using hnot
    -- `τ₁` maps `isPosBlack` bijectively to itself, and `τ₁ = τ₁⁻¹`
    have h2 : isPosBlack n (τ₁ (τ₁ x)) := hB (τ₁ x) h1
    rw [hmem.1.1.apply_apply] at h2
    exact hx h2
  have hcardE : ((Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Even x.1).card = n := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (evenFinEquiv n)).symm.trans (Fintype.card_fin n)
  have hcardO : ((Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ ¬ Even x.1).card = n := by
    have h : (Finset.univ.filter fun x : Fin (2 * n) ↦ ¬ Even x.1) =
        Finset.univ.filter fun x : Fin (2 * n) ↦ Odd x.1 := by
      ext x; simp [Nat.not_even_iff_odd]
    rw [h, ← Fintype.card_subtype]
    exact (Fintype.card_congr (oddFinEquiv n)).symm.trans (Fintype.card_fin n)
  refine bipartite_nonorientable_pos_parity_aux hmem.1.1 hmem.1.2.1 hmem.1.2.2.2.1
    (fun x ↦ Even x.1) hcardE hcardO fun x hxf ↦ ⟨fun hx hev ↦ ?_, fun hx ↦ ?_⟩
  · have hb1 : isPosBlack n (x, true) := (isPosBlack_iff n (x, true)).2 (by simp [hx])
    have hb2 := hB (x, true) hb1
    rw [isPosBlack_iff, hxf] at hb2
    simp [hev] at hb2
  · have hw1 : isPosWhite n (x, true) := by simp [isPosWhite_iff, isPosBlack_iff, hx]
    have hw2 := hW (x, true) hw1
    simpa [isPosWhite_iff, isPosBlack_iff, hxf] using hw2

/-- **Section 3.2 non-orientable odd-cut lemma (0-based `Odd u.1` = 1-based even)**: every
`τ₁ ∈ bipartiteNonorientableRibbonGraphs k p n` also maps at least one `Odd u.1` positive label to
a positive label. -/
theorem exists_odd_pos_of_mem_bipartiteNonorientable {k p n : ℕ}
    {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)}
    (hτ₁ : τ₁ ∈ bipartiteNonorientableRibbonGraphs k p n) :
    ∃ u : Fin (2 * n), Odd u.1 ∧ (τ₁ (u, true)).2 = true := by
  have hmem := (mem_bipartiteNonorientableRibbonGraphs_iff).1 hτ₁
  have hB := hmem.2.1
  have hW : ∀ x, isPosWhite n x → isPosWhite n (τ₁ x) := fun x hx ↦ by
    by_contra hnot
    have h1 : isPosBlack n (τ₁ x) := by simpa [isPosWhite_iff] using hnot
    have h2 : isPosBlack n (τ₁ (τ₁ x)) := hB (τ₁ x) h1
    rw [hmem.1.1.apply_apply] at h2
    exact hx h2
  have hcardO : ((Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Odd x.1).card = n := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (oddFinEquiv n)).symm.trans (Fintype.card_fin n)
  have hcardE : ((Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ ¬ Odd x.1).card = n := by
    have h : (Finset.univ.filter fun x : Fin (2 * n) ↦ ¬ Odd x.1) =
        Finset.univ.filter fun x : Fin (2 * n) ↦ Even x.1 := by
      ext x; simp [Nat.not_odd_iff_even]
    rw [h, ← Fintype.card_subtype]
    exact (Fintype.card_congr (evenFinEquiv n)).symm.trans (Fintype.card_fin n)
  refine bipartite_nonorientable_pos_parity_aux hmem.1.1 hmem.1.2.1 hmem.1.2.2.2.1
    (fun x ↦ Odd x.1) hcardO hcardE fun x hxf ↦ ⟨fun hx hodd ↦ ?_, fun hx ↦ ?_⟩
  · have hw1 : isPosWhite n (x, true) := by
      simp [isPosWhite_iff, isPosBlack_iff, Nat.not_even_iff_odd.2 hx]
    have hw2 := hW (x, true) hw1
    have hev : Even (τ₁ (x, true)).1.1 := by
      simpa [isPosWhite_iff, isPosBlack_iff, hxf] using hw2
    exact Nat.not_odd_iff_even.2 hev hodd
  · have hb1 : isPosBlack n (x, true) := (isPosBlack_iff n (x, true)).2
      (by simp [Nat.not_odd_iff_even.1 hx])
    have hb2 := hB (x, true) hb1
    rw [isPosBlack_iff, hxf] at hb2
    exact Nat.not_even_iff_odd.1 (by simpa using hb2)

end MinimalOddCut

end Papers.arxiv_2510_22308
