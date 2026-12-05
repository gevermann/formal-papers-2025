/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.BruhatZariski
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Preliminaries: Shifted Flags, Borel Line Stabilizers, and Orbit Correspondences

Section 2 and the opening of Section 3 of Colarusso--Evens,
*Orbits on a product of two flags and a line and the Bruhat order, I* (`arXiv:2502.10912`),
developed over an arbitrary field $K$ on the canonical carriers `GL (Fin n) K`,
`TauCeti.upperTriangularGroup (Fin n) K`, `Module.CompleteFlag K n (Fin n → K)`, and
`Projectivization K (Fin n → K)`.

## Indexing convention

Paper indices $1, \dots, n$ are zero-based in Lean as `0, ..., Fin.last (n - 1) : Fin n`
(so paper index $i$ corresponds to $i_{\mathrm{Lean}} : \mathrm{Fin}\,n$ with
$i_{\mathrm{Lean}}.\mathrm{val} = i - 1$).

## Main declarations

* `Papers.arxiv_2502_10912.iCycle`: the $(i + 1)$-cycle $(i, i - 1, \dots, 0) \in \mathfrak{S}_n$
  with evaluation lemmas (`iCycle_apply_zero`, `iCycle_apply_of_pos_le`, `iCycle_apply_of_gt`,
  `iCycle_symm_apply_of_lt`, `iCycle_symm_apply_self`, `iCycle_symm_apply_of_gt`, `iCycle_zero`).
* `shiftedStdFlag` ($\mathcal{E}^i$), `shiftedBorel` ($B^i$), `shiftedBorel_eq_map_conj`,
  `mem_shiftedBorel_iff`, `diagonalTorus_le_shiftedBorel`.
* `Papers.arxiv_2502_10912.stdLine` ($[e_i]$), `borelLineOrb` ($\mathcal{O}_i$),
  `mem_borelLineOrb_iff`, `borelLineOrb_eq_schubertStratum`, `pairwise_disjoint_borelLineOrb`,
  `iUnion_borelLineOrb_eq_univ`.
* `Papers.arxiv_2502_10912.borelLineStab` ($S_i = \mathrm{Stab}_B([e_i])$),
  `mem_borelLineStab_iff`, `inter_shiftedBorel_eq_borelLineStab` ($B \cap B^i = S_i$),
  `isIrreducible_borelLineStab`, `borelLineStab_zero`, `topLeftBorel`,
  `borelLineStab_last_eq_topLeftBorel_sup_center`, `topLeftBorelOrbitEquivLastStabOrbit`.
* Orbit correspondences:
  `glDiagTripleOrbitEquivBorelFlagProj`, `borelFlagProjOrbitEquivSigma`,
  `borelFlagLineOrbEquivStabOrbit`, `sigmaStabOrbitEquivGLDiagTripleOrbit`.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`):

* `\label{nota:standard}`: `Module.CompleteFlag` (from `PaperLib`).
* `\label{eq:introiflag}`, `\label{eq:Fiflag}`: `iCycle`, `shiftedStdFlag`,
  `mem_shiftedStdFlag_subspace_of_le`, `shiftedStdFlag_subspace_of_gt`, `shiftedBorel`.
* `\label{eq:Gdeltacorres}`: `glDiagTripleOrbitEquivBorelFlagProj`.
* `\label{eq:orbitspacedecomp}`: `borelLineOrb`, `pairwise_disjoint_borelLineOrb`,
  `iUnion_borelLineOrb_eq_univ`, `borelFlagProjOrbitEquivSigma`.
* `\label{eq:Sicorres}`: `borelLineStab`, `borelFlagLineOrbEquivStabOrbit`.
* `\label{eq:allthecorres}`: `sigmaStabOrbitEquivGLDiagTripleOrbit`.
* `\label{r:specialcase}`: `borelLineStab_zero`, `topLeftBorel`,
  `borelLineStab_last_eq_topLeftBorel_sup_center`, `topLeftBorelOrbitEquivLastStabOrbit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Module Module.CompleteFlag

/-! ### The $(i + 1)$-cycle $\sigma_i = (i, i - 1, \dots, 0)$ -/

section ICycle

variable {n : ℕ}

/-- The $(i + 1)$-cycle $\sigma_i = (i, i - 1, \dots, 1, 0) \in \mathfrak{S}_n$ sending
$0 \mapsto i$, $m \mapsto m - 1$ for $0 < m \le i$, and fixing $m > i$. -/
def iCycle (i : Fin n) : Equiv.Perm (Fin n) where
  toFun j :=
    if j.val = 0 then i
    else if h : j.val ≤ i.val then ⟨j.val - 1, by omega⟩
    else j
  invFun j :=
    if h : j.val < i.val then ⟨j.val + 1, by omega⟩
    else if j.val = i.val then ⟨0, by omega⟩
    else j
  left_inv j := by
    dsimp only
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]
      exact Fin.ext h0.symm
    · by_cases hle : j.val ≤ i.val
      · have hlt : j.val - 1 < i.val := by omega
        simp only [h0, ↓reduceIte, hle, ↓reduceDIte, hlt]
        exact Fin.ext (show j.val - 1 + 1 = j.val by omega)
      · have h1 : ¬ j.val < i.val := by omega
        have h2 : j.val ≠ i.val := by omega
        simp only [h0, ↓reduceIte, hle, ↓reduceDIte, h1, h2]
  right_inv j := by
    dsimp only
    by_cases hlt : j.val < i.val
    · have h1 : j.val + 1 ≠ 0 := by omega
      have h2 : j.val + 1 ≤ i.val := by omega
      simp only [hlt, ↓reduceDIte, h1, ↓reduceIte, h2]
      exact Fin.ext (show j.val + 1 - 1 = j.val by omega)
    · by_cases heq : j.val = i.val
      · have hj : j = i := Fin.ext heq
        subst hj
        simp
      · have h1 : j.val ≠ 0 := by omega
        have h2 : ¬ j.val ≤ i.val := by omega
        simp only [hlt, ↓reduceDIte, heq, ↓reduceIte, h1, h2]

/-- Value of `iCycle i` at $0$ (when $n = m + 1$): $\sigma_i(0) = i$. -/
@[simp, grind =]
theorem iCycle_apply_zero {m : ℕ} (i : Fin (m + 1)) : iCycle i 0 = i := by
  simp [iCycle]

/-- Value of `iCycle i` on $0 < j \le i$: $\sigma_i(j) = j - 1$. -/
theorem iCycle_apply_of_pos_le {i j : Fin n} (h0 : 0 < j.val) (hle : j ≤ i) :
    iCycle i j = ⟨j.val - 1, by omega⟩ := by
  have hne : j.val ≠ 0 := by omega
  simp [iCycle, hne, hle]

/-- Value of `iCycle i` on $j > i$: $\sigma_i(j) = j$. -/
theorem iCycle_apply_of_gt {i j : Fin n} (hgt : i < j) : iCycle i j = j := by
  have hne : j.val ≠ 0 := by have : i.val < j.val := hgt; omega
  simp [iCycle, hne, not_le_of_gt hgt]

/-- Value of `(iCycle i)⁻¹` on $j < i$: $\sigma_i^{-1}(j) = j + 1$. -/
theorem iCycle_symm_apply_of_lt {i j : Fin n} (hlt : j < i) :
    (iCycle i)⁻¹ j = ⟨j.val + 1, by omega⟩ := by
  simp [iCycle, Equiv.Perm.inv_def, hlt]

/-- Value of `(iCycle i)⁻¹` at $i$: $\sigma_i^{-1}(i) = 0$. -/
@[simp, grind =]
theorem iCycle_symm_apply_self (i : Fin n) : (iCycle i)⁻¹ i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by
  simp [iCycle, Equiv.Perm.inv_def]

/-- Value of `(iCycle i)⁻¹` on $j > i$: $\sigma_i^{-1}(j) = j$. -/
theorem iCycle_symm_apply_of_gt {i j : Fin n} (hgt : i < j) : (iCycle i)⁻¹ j = j := by
  have h2 : j.val ≠ i.val := by have : i.val < j.val := hgt; omega
  simp [iCycle, Equiv.Perm.inv_def, not_lt_of_gt hgt, h2]

/-- When $i = 0$, the cycle $\sigma_0$ is the identity permutation. -/
@[simp, grind =]
theorem iCycle_zero {m : ℕ} : iCycle (0 : Fin (m + 1)) = 1 := by
  ext j
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · have : j = 0 := Fin.ext hj
    subst this; simp
  · rw [iCycle_apply_of_gt (Fin.lt_def.2 hj)]; rfl

end ICycle

/-! ### Shifted standard flag $\mathcal{E}^i$ and shifted Borel subgroup $B^i$ -/

section ShiftedFlagAndBorel

variable (K : Type*) [Field K] {n : ℕ}

/-- The shifted standard complete flag
$\mathcal{E}^i = (e_i \subset e_0 \subset \dots \subset e_{i-1} \subset e_{i+1} \subset \dots)$
(`iCycle i • stdCompleteFlag K n`), corresponding to `\label{eq:introiflag}` and
`\label{eq:Fiflag}`. -/
noncomputable def shiftedStdFlag (i : Fin n) : CompleteFlag K n (Fin n → K) :=
  TauCeti.permutationGL (k := K) (iCycle i) • stdCompleteFlag K n

/-- Definitional unfolding of `Module.CompleteFlag.shiftedStdFlag`. -/
theorem shiftedStdFlag_def (i : Fin n) :
    shiftedStdFlag K i = TauCeti.permutationGL (k := K) (iCycle i) • stdCompleteFlag K n := by rfl

/-- When $i = 0$, $\mathcal{E}^0$ coincides with the standard complete flag. -/
@[simp, grind =]
theorem shiftedStdFlag_zero {m : ℕ} :
    shiftedStdFlag K (0 : Fin (m + 1)) = stdCompleteFlag K (m + 1) := by
  rw [shiftedStdFlag_def, iCycle_zero, map_one, one_smul]

/-- Permutation matrix action on a vector `x : Fin n → K` is composition with `w⁻¹`. -/
theorem permutationGL_mulVec (w : Equiv.Perm (Fin n)) (x : Fin n → K) :
    (TauCeti.permutationGL (k := K) w : Matrix (Fin n) (Fin n) K) *ᵥ x = x ∘ w.symm := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  have hentry : ∀ c : Fin n,
      (TauCeti.permutationGL (k := K) w : Matrix (Fin n) (Fin n) K) r c =
        if r = w c then 1 else 0 := fun c ↦ by
    have h1 := TauCeti.coe_mul_permutationGL_apply (k := K) (1 : GL (Fin n) K) w r c
    rw [one_mul, Units.val_one] at h1
    rw [h1, Matrix.one_apply]
  simp_rw [hentry]
  rw [Finset.sum_eq_single (w.symm r)]
  · simp
  · intro c _ hc
    have hne : r ≠ w c := fun h ↦ hc (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Coordinate-vanishing characterization of the $\ell$-th subspace of `w • stdCompleteFlag K n`. -/
theorem mem_permutationGL_smul_stdCompleteFlag_iff (w : Equiv.Perm (Fin n)) (ℓ : Fin (n + 1))
    (v : Fin n → K) :
    v ∈ (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n).subspace ℓ ↔
      ∀ j : Fin n, ℓ ≤ (w.symm j).castSucc → v j = 0 := by
  rw [smul_subspace, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩ j hj
    change ((TauCeti.permutationGL (k := K) w : Matrix (Fin n) (Fin n) K) *ᵥ x) j = 0
    rw [permutationGL_mulVec]
    exact mem_stdCompleteFlag_subspace_iff.1 hx (w.symm j) hj
  · intro hv
    refine ⟨v ∘ w, mem_stdCompleteFlag_subspace_iff.2 fun j hj ↦ by
      simpa using hv (w j) (by simpa using hj), ?_⟩
    change (TauCeti.permutationGL (k := K) w : Matrix (Fin n) (Fin n) K) *ᵥ (v ∘ w) = v
    rw [permutationGL_mulVec]
    ext j; simp

/-- For $1 \le \ell \le i$, a vector lies in $(\mathcal{E}^i)_\ell$ iff its coordinates outside
$\{i\} \cup \{j : j + 1 < \ell\}$ vanish. -/
theorem mem_shiftedStdFlag_subspace_of_le (i : Fin n) {ℓ : Fin (n + 1)}
    (h1 : 1 ≤ ℓ.val) (hle : ℓ.val ≤ i.val) (v : Fin n → K) :
    v ∈ (shiftedStdFlag K i).subspace ℓ ↔
      ∀ j : Fin n, j ≠ i → ℓ.val ≤ j.val + 1 → v j = 0 := by
  rw [shiftedStdFlag_def, mem_permutationGL_smul_stdCompleteFlag_iff]
  constructor
  · intro h j hji hj
    apply h j
    rw [Fin.le_def, Fin.val_castSucc]
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have := iCycle_symm_apply_of_lt hlt
      change ℓ.val ≤ ((iCycle i)⁻¹ j).val
      rw [this]; exact hj
    · have := iCycle_symm_apply_of_gt hgt
      change ℓ.val ≤ ((iCycle i)⁻¹ j).val
      rw [this]; have : i.val < j.val := hgt; omega
  · intro h j hj
    rw [Fin.le_def, Fin.val_castSucc] at hj
    change ℓ.val ≤ ((iCycle i)⁻¹ j).val at hj
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [iCycle_symm_apply_of_lt hlt] at hj
      exact h j hlt.ne hj
    · rw [iCycle_symm_apply_self] at hj
      dsimp only at hj; omega
    · rw [iCycle_symm_apply_of_gt hgt] at hj
      have : i.val < j.val := hgt
      exact h j hgt.ne' (by omega)

/-- For $\ell > i$, $(\mathcal{E}^i)_\ell$ coincides with the standard subspace
$(\mathcal{E})_\ell = \mathrm{span}\{e_0, \dots, e_{\ell - 1}\}$. -/
theorem shiftedStdFlag_subspace_of_gt (i : Fin n) {ℓ : Fin (n + 1)} (hgt : i.val < ℓ.val) :
    (shiftedStdFlag K i).subspace ℓ = (stdCompleteFlag K n).subspace ℓ := by
  ext v
  rw [shiftedStdFlag_def, mem_permutationGL_smul_stdCompleteFlag_iff,
    mem_stdCompleteFlag_subspace_iff]
  constructor
  · intro h j hj
    have hjv : ℓ.val ≤ j.val := hj
    have hij : i < j := Fin.lt_def.2 (by omega)
    apply h j
    change ℓ.val ≤ ((iCycle i)⁻¹ j).val
    rw [iCycle_symm_apply_of_gt hij]; exact hjv
  · intro h j hj
    change ℓ.val ≤ ((iCycle i)⁻¹ j).val at hj
    rcases lt_trichotomy j i with hlt | rfl | hgt'
    · rw [iCycle_symm_apply_of_lt hlt] at hj
      have : j.val < i.val := hlt; dsimp only at hj; omega
    · rw [iCycle_symm_apply_self] at hj
      dsimp only at hj; omega
    · rw [iCycle_symm_apply_of_gt hgt'] at hj
      exact h j (Fin.le_def.2 hj)

/-- The shifted Borel subgroup $B^i = \mathrm{Stab}_{\mathrm{GL}_n(K)}(\mathcal{E}^i)$. -/
noncomputable def shiftedBorel (i : Fin n) : Subgroup (GL (Fin n) K) :=
  MulAction.stabilizer (GL (Fin n) K) (shiftedStdFlag K i)

/-- Definitional unfolding of `Module.CompleteFlag.shiftedBorel`. -/
theorem shiftedBorel_def (i : Fin n) :
    shiftedBorel K i = MulAction.stabilizer (GL (Fin n) K) (shiftedStdFlag K i) := by rfl

/-- $B^i$ is the $\sigma_i$-conjugate of the standard upper-triangular Borel subgroup $B$. -/
theorem shiftedBorel_eq_map_conj (i : Fin n) :
    shiftedBorel K i =
      (TauCeti.upperTriangularGroup (Fin n) K).map
        (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom := by
  ext g
  rw [shiftedBorel_def, MulAction.mem_stabilizer_iff, shiftedStdFlag_def, Subgroup.mem_map]
  constructor
  · intro hg
    let b := (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * g *
      TauCeti.permutationGL (k := K) (iCycle i)
    have hb : b ∈ TauCeti.upperTriangularGroup (Fin n) K := by
      rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff]
      simp only [b, mul_smul, hg, inv_smul_smul]
    exact ⟨b, hb, by simp only [b, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
  · rintro ⟨b, hb, rfl⟩
    have hbfix : b • stdCompleteFlag K n = stdCompleteFlag K n :=
      MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ hb)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_smul, inv_smul_smul, hbfix]

/-- Explicit matrix-entry characterization of membership in `shiftedBorel K i`:
$g \in B^i \iff \forall r\, c,\; \sigma_i^{-1}(c) < \sigma_i^{-1}(r) \implies g_{r, c} = 0$. -/
theorem mem_shiftedBorel_iff (i : Fin n) {g : GL (Fin n) K} :
    g ∈ shiftedBorel K i ↔
      ∀ r c : Fin n, (iCycle i)⁻¹ c < (iCycle i)⁻¹ r →
        (g : Matrix (Fin n) (Fin n) K) r c = 0 := by
  rw [shiftedBorel_eq_map_conj, Subgroup.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩ r c hcr
    have hconj : (((MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom b :
        GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r c =
        (b : Matrix (Fin n) (Fin n) K) ((iCycle i)⁻¹ r) ((iCycle i)⁻¹ c) := by
      have hgl : (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom b =
          (TauCeti.permutationGL (k := K) (iCycle i)⁻¹)⁻¹ * b *
            TauCeti.permutationGL (k := K) (iCycle i)⁻¹ := by
        simp [MulAut.conj_apply]
      rw [hgl]
      exact TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := K) (iCycle i)⁻¹ b r c
    rw [hconj]
    exact TauCeti.UpperTriangularGroup.mem_iff.1 hb hcr
  · intro hg
    let b := (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * g *
      TauCeti.permutationGL (k := K) (iCycle i)
    refine ⟨b, TauCeti.UpperTriangularGroup.mem_iff.2 fun r c hcr ↦ ?_, by
      simp only [b, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
    have h1 := TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := K)
      (iCycle i) g r c
    change (b : Matrix (Fin n) (Fin n) K) r c = 0
    rw [show b = (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ * g *
      TauCeti.permutationGL (k := K) (iCycle i) from rfl, h1]
    exact hg (iCycle i r) (iCycle i c) (by simpa using hcr)

/-- The diagonal torus $H \le \mathrm{GL}_n(K)$ is contained in every shifted Borel subgroup
$B^i$. -/
theorem diagonalTorus_le_shiftedBorel (i : Fin n) :
    TauCeti.diagonalTorus K n ≤ shiftedBorel K i := by
  intro g hg
  rw [mem_shiftedBorel_iff]
  intro r c hcr
  have hne : r ≠ c := fun h ↦ by subst h; exact lt_irrefl _ hcr
  exact (TauCeti.mem_diagonalTorus_iff.1 hg) hne

/-- When $i = 0$, $B^0$ is the standard upper-triangular Borel subgroup $B$. -/
@[simp, grind =]
theorem shiftedBorel_zero {m : ℕ} :
    shiftedBorel K (0 : Fin (m + 1)) = TauCeti.upperTriangularGroup (Fin (m + 1)) K := by
  rw [shiftedBorel_def, shiftedStdFlag_zero, stabilizer_stdCompleteFlag]

end ShiftedFlagAndBorel

/-! ### Standard lines $[e_i]$, $B$-orbits $\mathcal{O}_i$, and stabilizers $S_i$ -/

section LinesAndStabilizers

variable (K : Type*) [Field K] {n : ℕ}

/-- The $i$-th coordinate line $[e_i] \in \mathbb{P}(K^n)$. -/
def stdLine (i : Fin n) : Projectivization K (Fin n → K) :=
  Projectivization.mk K (Pi.single i (1 : K) : Fin n → K) (by
    intro h; exact (one_ne_zero (α := K)) (by simpa using congrFun h i))

/-- Definitional unfolding of `stdLine`. -/
theorem stdLine_def (i : Fin n) :
    stdLine K i = Projectivization.mk K (Pi.single i (1 : K) : Fin n → K) (by
      intro h; exact (one_ne_zero (α := K)) (by simpa using congrFun h i)) := by rfl

/-- The $B$-orbit $\mathcal{O}_i \coloneqq B \cdot [e_i] \subseteq \mathbb{P}(K^n)$ through the
$i$-th coordinate line. -/
def borelLineOrb (i : Fin n) : Set (Projectivization K (Fin n → K)) :=
  MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) (stdLine K i)

/-- Definitional unfolding of `borelLineOrb`. -/
theorem borelLineOrb_def (i : Fin n) :
    borelLineOrb K i = MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) (stdLine K i) := by
  rfl

/-- The coordinate line $[e_i]$ belongs to its own $B$-orbit $\mathcal{O}_i$. -/
@[simp]
theorem stdLine_mem_borelLineOrb (i : Fin n) : stdLine K i ∈ borelLineOrb K i := by
  rw [borelLineOrb_def]; exact MulAction.mem_orbit_self _

/-- Coordinate characterization of $\mathcal{O}_i = B \cdot [e_i]$:
$[v] \in \mathcal{O}_i \iff v_i \ne 0 \wedge \forall j > i,\, v_j = 0$. -/
theorem mem_borelLineOrb_iff (i : Fin n) {v : Fin n → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ borelLineOrb K i ↔ v i ≠ 0 ∧ ∀ j : Fin n, i < j → v j = 0 := by
  rw [borelLineOrb_def, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨b, hb⟩
    have hmk : (b : GL (Fin n) K) • stdLine K i =
        Projectivization.mk K ((b : GL (Fin n) K) • (Pi.single i (1 : K) : Fin n → K))
          ((smul_ne_zero_iff_ne (b : GL (Fin n) K)).2
            (by intro h; exact (one_ne_zero (α := K)) (by simpa using congrFun h i))) := rfl
    rw [Subgroup.smul_def, hmk, Projectivization.mk_eq_mk_iff] at hb
    obtain ⟨c, hc⟩ := hb
    have hbv : ∀ j, c.1 * v j = ((b : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) j i :=
      fun j ↦ by
        have := congrFun hc j
        simpa [Units.smul_def, Matrix.mulVec_single_one] using this
    have hbii : ((b : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i ≠ 0 := by
      rw [← TauCeti.UpperTriangularGroup.diag_apply_val b i]
      exact (TauCeti.UpperTriangularGroup.diag b i).ne_zero
    refine ⟨right_ne_zero_of_mul (by rw [hbv i]; exact hbii), fun j hij ↦ ?_⟩
    have h0 : c.1 * v j = 0 := by
      rw [hbv j, TauCeti.UpperTriangularGroup.mem_iff.1 b.2 hij]
    exact (mul_eq_zero.1 h0).resolve_left c.ne_zero
  · rintro ⟨hvi, hvgt⟩
    let M : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun r c ↦ if c = i then v r else if r = c then 1 else 0
    have hM_up : M.IsUpperTriangular := by
      intro r c hcr
      dsimp only [M, Matrix.of_apply]
      split_ifs with h1 h2
      · subst h1; exact hvgt r hcr
      · exfalso; subst h2; exact lt_irrefl _ hcr
      · rfl
    have hM_det : M.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hM_up]
      refine Finset.prod_ne_zero_iff.2 fun r _ ↦ ?_
      dsimp only [M, Matrix.of_apply]
      split_ifs with h1 h2
      · subst h1; exact hvi
      · exact one_ne_zero
      · exact (h2 rfl).elim
    let g : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM_det
    have hgB : g ∈ TauCeti.upperTriangularGroup (Fin n) K :=
      TauCeti.UpperTriangularGroup.mem_iff.2 hM_up
    refine ⟨⟨g, hgB⟩, ?_⟩
    have hmk : (⟨g, hgB⟩ : TauCeti.upperTriangularGroup (Fin n) K) • stdLine K i =
        Projectivization.mk K (g • (Pi.single i (1 : K) : Fin n → K))
          ((smul_ne_zero_iff_ne g).2
            (by intro h; exact (one_ne_zero (α := K)) (by simpa using congrFun h i))) := rfl
    rw [hmk, Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    ext r
    simp [g, M, Units.smul_def]

/-- The $B$-orbit $\mathcal{O}_i$ coincides with the $i$-th projective Schubert stratum
`Projectivization.schubertStratum n K i`. -/
theorem borelLineOrb_eq_schubertStratum (i : Fin n) :
    borelLineOrb K i = Projectivization.schubertStratum n K i := by
  ext L
  induction L using Projectivization.ind with | h v hv =>
  rw [mem_borelLineOrb_iff, Projectivization.mk_mem_schubertStratum_iff]

/-- The $B$-orbits $\{\mathcal{O}_i\}_{i \in \mathrm{Fin}\,n}$ on $\mathbb{P}(K^n)$ are pairwise
disjoint. -/
theorem pairwise_disjoint_borelLineOrb :
    Pairwise (Function.onFun Disjoint (borelLineOrb K (n := n))) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro L hLi hLj
  induction L using Projectivization.ind with | h v hv =>
  rw [mem_borelLineOrb_iff] at hLi hLj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hLj.1 (hLi.2 j hlt)
  · exact hLi.1 (hLj.2 i hgt)

/-- The $B$-orbits $\{\mathcal{O}_i\}_{i \in \mathrm{Fin}\,n}$ cover $\mathbb{P}(K^n)$. -/
theorem iUnion_borelLineOrb_eq_univ : (⋃ i : Fin n, borelLineOrb K i) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun L ↦ ?_
  induction L using Projectivization.ind with | h v hv =>
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ v j ≠ 0
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv; ext j
    have : j ∉ S := by rw [h]; exact Finset.notMem_empty j
    simpa [S] using this
  let i : Fin n := S.max' hSne
  refine Set.mem_iUnion.2 ⟨i, (mem_borelLineOrb_iff K i hv).2 ⟨?_, fun j hij ↦ ?_⟩⟩
  · exact (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
  · by_contra hne
    have hle : j ≤ i := Finset.le_max' S j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
    exact not_lt_of_ge hle hij

/-- The stabilizer $S_i \coloneqq \mathrm{Stab}_B([e_i]) \le \mathrm{GL}_n(K)$ of the $i$-th
coordinate line inside the upper-triangular Borel subgroup $B$. -/
def borelLineStab (i : Fin n) : Subgroup (GL (Fin n) K) :=
  TauCeti.upperTriangularGroup (Fin n) K ⊓ MulAction.stabilizer (GL (Fin n) K) (stdLine K i)

/-- Definitional unfolding of `borelLineStab`. -/
theorem borelLineStab_def (i : Fin n) :
    borelLineStab K i =
      TauCeti.upperTriangularGroup (Fin n) K ⊓
        MulAction.stabilizer (GL (Fin n) K) (stdLine K i) := by rfl

/-- Explicit matrix-entry characterization of $S_i = \mathrm{Stab}_B([e_i])$: an upper-triangular
matrix $g \in B$ stabilizes $[e_i]$ iff its column-$i$ entries above the diagonal vanish. -/
theorem mem_borelLineStab_iff (i : Fin n) {g : GL (Fin n) K} :
    g ∈ borelLineStab K i ↔
      g ∈ TauCeti.upperTriangularGroup (Fin n) K ∧
        ∀ r : Fin n, r < i → (g : Matrix (Fin n) (Fin n) K) r i = 0 := by
  rw [borelLineStab_def, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  refine and_congr_right fun hgB ↦ ?_
  have hmk : g • stdLine K i =
      Projectivization.mk K (g • (Pi.single i (1 : K) : Fin n → K))
        ((smul_ne_zero_iff_ne g).2
          (by intro h; exact (one_ne_zero (α := K)) (by simpa using congrFun h i))) := rfl
  rw [hmk, stdLine_def, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩ r hri
    have h1 := congrFun hc r
    have hri' : r ≠ i := hri.ne
    simpa [Units.smul_def, Matrix.mulVec_single_one, Pi.single_eq_of_ne hri'] using h1.symm
  · intro hcol
    have hgii : (g : Matrix (Fin n) (Fin n) K) i i ≠ 0 := by
      have hval := TauCeti.UpperTriangularGroup.diag_apply_val
        (⟨g, hgB⟩ : TauCeti.upperTriangularGroup (Fin n) K) i
      change ((TauCeti.UpperTriangularGroup.diag
        (⟨g, hgB⟩ : TauCeti.upperTriangularGroup (Fin n) K) i : Kˣ) : K) =
        (g : Matrix (Fin n) (Fin n) K) i i at hval
      rw [← hval]
      exact (TauCeti.UpperTriangularGroup.diag
        (⟨g, hgB⟩ : TauCeti.upperTriangularGroup (Fin n) K) i).ne_zero
    refine ⟨Units.mk0 ((g : Matrix (Fin n) (Fin n) K) i i) hgii, ?_⟩
    ext r
    change ((g : Matrix (Fin n) (Fin n) K) i i) * (Pi.single i (1 : K) : Fin n → K) r =
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ (Pi.single i (1 : K) : Fin n → K)) r
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rcases lt_trichotomy r i with hlt | rfl | hgt
    · rw [Pi.single_eq_of_ne hlt.ne, mul_zero, hcol r hlt]
    · simp
    · rw [Pi.single_eq_of_ne hgt.ne', mul_zero, TauCeti.UpperTriangularGroup.mem_iff.1 hgB hgt]

/-- Fundamental intersection identity: $B \cap B^i = S_i$. -/
theorem inter_shiftedBorel_eq_borelLineStab (i : Fin n) :
    TauCeti.upperTriangularGroup (Fin n) K ⊓ shiftedBorel K i = borelLineStab K i := by
  ext g
  rw [Subgroup.mem_inf, mem_shiftedBorel_iff, mem_borelLineStab_iff]
  have hself : ((iCycle i)⁻¹ i).val = 0 := by rw [iCycle_symm_apply_self]
  refine and_congr_right fun hgB ↦ ⟨fun hBi r hri ↦ ?_, fun hcol r c hcr ↦ ?_⟩
  · apply hBi r i
    have hrv : ((iCycle i)⁻¹ r).val = r.val + 1 := congrArg Fin.val (iCycle_symm_apply_of_lt hri)
    exact Fin.lt_def.2 (by omega)
  · have hcrv : ((iCycle i)⁻¹ c).val < ((iCycle i)⁻¹ r).val := hcr
    rcases lt_trichotomy c i with hci | rfl | hci
    · have hcv : ((iCycle i)⁻¹ c).val = c.val + 1 := congrArg Fin.val (iCycle_symm_apply_of_lt hci)
      rcases lt_trichotomy r i with hri | rfl | hri
      · have hrv : ((iCycle i)⁻¹ r).val = r.val + 1 :=
          congrArg Fin.val (iCycle_symm_apply_of_lt hri)
        have hlt : c < r := Fin.lt_def.2 (by omega)
        exact TauCeti.UpperTriangularGroup.mem_iff.1 hgB hlt
      · omega
      · exact TauCeti.UpperTriangularGroup.mem_iff.1 hgB (hci.trans hri)
    · rcases lt_trichotomy r c with hrc | rfl | hrc
      · exact hcol r hrc
      · exact (lt_irrefl _ hcr).elim
      · exact TauCeti.UpperTriangularGroup.mem_iff.1 hgB hrc
    · have hcv : ((iCycle i)⁻¹ c).val = c.val := congrArg Fin.val (iCycle_symm_apply_of_gt hci)
      have hci' : i.val < c.val := hci
      rcases lt_trichotomy r i with hri | rfl | hri
      · have hrv : ((iCycle i)⁻¹ r).val = r.val + 1 :=
          congrArg Fin.val (iCycle_symm_apply_of_lt hri)
        have hri' : r.val < i.val := hri
        omega
      · omega
      · have hrv : ((iCycle i)⁻¹ r).val = r.val := congrArg Fin.val (iCycle_symm_apply_of_gt hri)
        have hlt : c < r := Fin.lt_def.2 (by omega)
        exact TauCeti.UpperTriangularGroup.mem_iff.1 hgB hlt

/-- The diagonal torus $H \le \mathrm{GL}_n(K)$ lies inside $S_i$. -/
theorem diagonalTorus_le_borelLineStab (i : Fin n) :
    TauCeti.diagonalTorus K n ≤ borelLineStab K i := by
  rw [← inter_shiftedBorel_eq_borelLineStab]
  exact le_inf (fun _ h ↦ TauCeti.UpperTriangularGroup.diagonalTorus_le h)
    (diagonalTorus_le_shiftedBorel K i)

/-- Over an infinite field $K$, the stabilizer subgroup $S_i \le \mathrm{GL}_n(K)$ is
Zariski-irreducible in `Matrix.GeneralLinearGroup.glZariskiTopology n K`. -/
theorem isIrreducible_borelLineStab [Infinite K] (i : Fin n) :
    @IsIrreducible (GL (Fin n) K) (Matrix.GeneralLinearGroup.glZariskiTopology n K)
      (borelLineStab K i : Set (GL (Fin n) K)) := by
  let V : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {M | M.IsUpperTriangular ∧ ∀ r : Fin n, r < i → M r i = 0}
      zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      add_mem' := fun hx hy ↦ ⟨fun _ _ h ↦ by simp [hx.1 h, hy.1 h],
        fun r hr ↦ by simp [hx.2 r hr, hy.2 r hr]⟩
      smul_mem' := fun c _ hx ↦ ⟨fun _ _ h ↦ by simp [hx.1 h],
        fun r hr ↦ by simp [hx.2 r hr]⟩ }
  have hEq : (borelLineStab K i : Set (GL (Fin n) K)) =
      {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K) ∈ V} := by
    ext g
    rw [SetLike.mem_coe, mem_borelLineStab_iff, Set.mem_ofPred_eq]
    exact and_congr_left fun _ ↦ TauCeti.UpperTriangularGroup.mem_iff
  rw [hEq]
  exact Matrix.GeneralLinearGroup.isIrreducible_glSubspace V (g₀ := 1)
    ⟨Matrix.blockTriangular_one, fun r hr ↦ Matrix.one_apply_ne hr.ne⟩

/-! ### Special cases $i = 0$ ($S_0 = B$) and $i = \mathrm{last}$ ($S_n = B_{n-1} \cdot Z$) -/

/-- Remark `\label{r:specialcase}` ($i = 1$ in one-based notation): $S_0 = B$. -/
@[simp, grind =]
theorem borelLineStab_zero {m : ℕ} :
    borelLineStab K (0 : Fin (m + 1)) = TauCeti.upperTriangularGroup (Fin (m + 1)) K := by
  rw [← inter_shiftedBorel_eq_borelLineStab, shiftedBorel_zero, inf_idem]

/-- The top-left embedded Borel subgroup $B_m \hookrightarrow \mathrm{GL}_{m + 1}(K)$ consisting of
upper-triangular matrices fixing the last standard basis vector $e_{\mathrm{last}}$ literally. -/
def topLeftBorel (m : ℕ) : Subgroup (GL (Fin (m + 1)) K) where
  carrier := {g | g ∈ TauCeti.upperTriangularGroup (Fin (m + 1)) K ∧
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) = 1 ∧
    ∀ r : Fin (m + 1), r < Fin.last m →
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) r (Fin.last m) = 0}
  one_mem' := ⟨one_mem _, by simp, fun r hr ↦ Matrix.one_apply_ne hr.ne⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_, fun r hr ↦ ?_⟩
    · simp only [Units.val_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single (Fin.last m)]
      · rw [ha.2.1, hb.2.1, mul_one]
      · intro j _ hj
        have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
        rw [hb.2.2 j hlt, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_ne j (Fin.last m) with rfl | hj
      · rw [ha.2.2 r hr, zero_mul]
      · rw [hb.2.2 j (lt_of_le_of_ne (Fin.le_last j) hj), mul_zero]
  inv_mem' {a} ha := by
    have hinvB : a⁻¹ ∈ TauCeti.upperTriangularGroup (Fin (m + 1)) K := inv_mem ha.1
    have hprod : ((a⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
        (a : Matrix (Fin (m + 1)) (Fin (m + 1)) K) = 1 := a.inv_val
    have hcol (r : Fin (m + 1)) :
        ((a⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) r (Fin.last m) =
          if r = Fin.last m then 1 else 0 := by
      have h1 := congrFun (congrFun hprod r) (Fin.last m)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [Finset.sum_eq_single (Fin.last m)] at h1
      · simpa [ha.2.1] using h1
      · intro j _ hj
        rw [ha.2.2 j (lt_of_le_of_ne (Fin.le_last j) hj), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact ⟨hinvB, by simpa using hcol (Fin.last m), fun r hr ↦ by simpa [hr.ne] using hcol r⟩

/-- Matrix-entry characterization of `topLeftBorel K m`. -/
@[simp, grind =]
theorem mem_topLeftBorel_iff (m : ℕ) {g : GL (Fin (m + 1)) K} :
    g ∈ topLeftBorel K m ↔
      g ∈ TauCeti.upperTriangularGroup (Fin (m + 1)) K ∧
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) = 1 ∧
        ∀ r : Fin (m + 1), r < Fin.last m →
          (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) r (Fin.last m) = 0 := Iff.rfl

/-- Remark `\label{r:specialcase}` ($i = n$ in one-based notation):
$S_{\mathrm{last}} = B_{n - 1} \cdot Z(\mathrm{GL}_n(K))$. -/
theorem borelLineStab_last_eq_topLeftBorel_sup_center (m : ℕ) :
    borelLineStab K (Fin.last m) = topLeftBorel K m ⊔ Subgroup.center (GL (Fin (m + 1)) K) := by
  apply le_antisymm
  · intro g hg
    rw [mem_borelLineStab_iff] at hg
    have hglast : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) ≠ 0 := by
      have hval := TauCeti.UpperTriangularGroup.diag_apply_val
        (⟨g, hg.1⟩ : TauCeti.upperTriangularGroup (Fin (m + 1)) K) (Fin.last m)
      change ((TauCeti.UpperTriangularGroup.diag
        (⟨g, hg.1⟩ : TauCeti.upperTriangularGroup (Fin (m + 1)) K) (Fin.last m) : Kˣ) : K) =
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) at hval
      rw [← hval]
      exact (TauCeti.UpperTriangularGroup.diag
        (⟨g, hg.1⟩ : TauCeti.upperTriangularGroup (Fin (m + 1)) K) (Fin.last m)).ne_zero
    let u : Kˣ := Units.mk0 ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m))
      hglast
    let z : GL (Fin (m + 1)) K := Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) u
    have hzZ : z ∈ Subgroup.center (GL (Fin (m + 1)) K) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨u, rfl⟩
    have hzinv : z⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) u⁻¹ := (map_inv _ u).symm
    have hzinvB : z⁻¹ ∈ TauCeti.upperTriangularGroup (Fin (m + 1)) K := by
      rw [hzinv]
      refine TauCeti.UpperTriangularGroup.mem_iff.2 fun r c hcr ↦ ?_
      have hne : r ≠ c := ne_of_gt hcr
      change Matrix.scalar (Fin (m + 1)) (u⁻¹ : Kˣ).1 r c = 0
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne]
    have hb : g * z⁻¹ ∈ topLeftBorel K m := by
      refine ⟨mul_mem hg.1 hzinvB, ?_, fun r hr ↦ ?_⟩
      · have hval : ((g * z⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
            (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
              Matrix.scalar (Fin (m + 1)) (u⁻¹ : Kˣ).1 := by
          rw [Units.val_mul, hzinv]; rfl
        rw [hval, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
        · rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
          exact mul_inv_cancel₀ hglast
        · intro j _ hj
          rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hval : ((g * z⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
            (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
              Matrix.scalar (Fin (m + 1)) (u⁻¹ : Kˣ).1 := by
          rw [Units.val_mul, hzinv]; rfl
        rw [hval, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
        · rw [hg.2 r hr, zero_mul]
        · intro j _ hj
          rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [show g = (g * z⁻¹) * z by group]
    exact mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hzZ)
  · refine sup_le ?_ ?_
    · intro g hg
      exact (mem_borelLineStab_iff K (Fin.last m)).2 ⟨hg.1, hg.2.2⟩
    · intro z hz
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
      obtain ⟨u, rfl⟩ := hz
      refine (mem_borelLineStab_iff K (Fin.last m)).2
        ⟨TauCeti.UpperTriangularGroup.mem_iff.2 fun r c hcr ↦ ?_, fun r hr ↦ ?_⟩
      · have hne : r ≠ c := ne_of_gt hcr
        change Matrix.scalar (Fin (m + 1)) (u : K) r c = 0
        rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne]
      · change Matrix.scalar (Fin (m + 1)) (u : K) r (Fin.last m) = 0
        rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hr.ne]

/-- Every scalar matrix acts trivially on `Module.CompleteFlag K n (Fin n → K)`. -/
theorem scalar_smul_completeFlag (u : Kˣ) (F : CompleteFlag K n (Fin n → K)) :
    Matrix.GeneralLinearGroup.scalar (Fin n) u • F = F := by
  ext k v
  rw [smul_subspace, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hmul :
        (Matrix.GeneralLinearGroup.scalar (Fin n) u : Matrix (Fin n) (Fin n) K).mulVecLin w =
          (u : K) • w := by
      ext j
      change (Matrix.scalar (Fin n) (u : K) *ᵥ w) j = (u : K) * w j
      rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [hmul]
    exact (F.subspace k).smul_mem _ hw
  · intro hv
    refine ⟨(u⁻¹ : Kˣ).1 • v, (F.subspace k).smul_mem _ hv, ?_⟩
    ext j
    change (Matrix.scalar (Fin n) (u : K) *ᵥ ((u⁻¹ : Kˣ).1 • v)) j = v j
    rw [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, Units.mul_inv, one_mul]

/-- Remark `\label{r:specialcase}`: $B_{n - 1}$-orbits on $\mathrm{Fl}_n(K^n)$ coincide
canonically with $S_n$-orbits on $\mathrm{Fl}_n(K^n)$ since central scalars act trivially on
complete flags. -/
noncomputable def topLeftBorelOrbitEquivLastStabOrbit (m : ℕ) :
    MulAction.orbitRel.Quotient (topLeftBorel K m)
      (CompleteFlag K (m + 1) (Fin (m + 1) → K)) ≃
      MulAction.orbitRel.Quotient (borelLineStab K (Fin.last m))
        (CompleteFlag K (m + 1) (Fin (m + 1) → K)) :=
  have hle : topLeftBorel K m ≤ borelLineStab K (Fin.last m) := by
    rw [borelLineStab_last_eq_topLeftBorel_sup_center]; exact le_sup_left
  Equiv.ofBijective
    (Quotient.lift (fun F ↦ (Quotient.mk'' F :
        MulAction.orbitRel.Quotient (borelLineStab K (Fin.last m)) _))
      fun _ F ⟨b, hb⟩ ↦ Quotient.sound' ⟨⟨b.1, hle b.2⟩, hb⟩)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂' q₁ q₂ (fun F₁ F₂ hF ↦ by
        obtain ⟨s, hs⟩ := Quotient.exact' hF
        have hs' : (s : GL (Fin (m + 1)) K) ∈
            topLeftBorel K m ⊔ Subgroup.center (GL (Fin (m + 1)) K) := by
          rw [← borelLineStab_last_eq_topLeftBorel_sup_center]; exact s.2
        have hnorm : Subgroup.center (GL (Fin (m + 1)) K) ≤
            Subgroup.normalizer (topLeftBorel K m : Set (GL (Fin (m + 1)) K)) := fun z hz ↦ by
          rw [Subgroup.mem_normalizer_iff]
          intro x
          have hcomm : z * x * z⁻¹ = x := by
            rw [← Subgroup.mem_center_iff.1 hz x]; group
          rw [hcomm]
        rw [Subgroup.mem_sup_of_right_le_normalizer_left hnorm] at hs'
        obtain ⟨b, hb, z, hz, hbz⟩ := hs'
        rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
        obtain ⟨u, rfl⟩ := hz
        refine Quotient.sound' ⟨⟨b, hb⟩, ?_⟩
        change b • F₂ = F₁
        have hsF : (s : GL (Fin (m + 1)) K) • F₂ = F₁ := hs
        rw [← hbz, mul_smul, scalar_smul_completeFlag] at hsF
        exact hsF) h,
     fun q ↦ Quotient.inductionOn' q fun F ↦ ⟨Quotient.mk'' F, rfl⟩⟩

@[simp, grind =]
theorem topLeftBorelOrbitEquivLastStabOrbit_mk (m : ℕ)
    (F : CompleteFlag K (m + 1) (Fin (m + 1) → K)) :
    topLeftBorelOrbitEquivLastStabOrbit K m (Quotient.mk'' F) = Quotient.mk'' F := by rfl

end LinesAndStabilizers

/-! ### Orbit correspondences (`\label{eq:Gdeltacorres}`--`\label{eq:allthecorres}`) -/

section OrbitCorrespondences

variable (K : Type*) [Field K] {n : ℕ}

/-- Equation `\label{eq:Gdeltacorres}`: canonical bijection between diagonal
$\mathrm{GL}_n(K)$-orbits on $\mathrm{Fl}_n \times \mathrm{Fl}_n \times \mathbb{P}^{n-1}$ and
diagonal $B$-orbits on $\mathrm{Fl}_n \times \mathbb{P}^{n-1}$, sending
$G_\Delta \cdot (\mathcal{E}, F', [v]) \leftrightarrow B \cdot (F', [v])$. -/
noncomputable def glDiagTripleOrbitEquivBorelFlagProj :
    MulAction.orbitRel.Quotient (GL (Fin n) K)
      (CompleteFlag K n (Fin n → K) × CompleteFlag K n (Fin n → K) ×
        Projectivization K (Fin n → K)) ≃
    MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K)) :=
  (Equiv.ofBijective
    (Quotient.lift (fun p : CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K) ↦
        (Quotient.mk'' (stdCompleteFlag K n, p.1, p.2) :
          MulAction.orbitRel.Quotient (GL (Fin n) K) _))
      fun p₁ p₂ hrel ↦ by
        obtain ⟨b, hb⟩ := hrel
        refine Quotient.sound' (⟨(b : GL (Fin n) K), ?_⟩ :
          MulAction.orbitRel (GL (Fin n) K) _ _ _)
        have hbfix : (b : GL (Fin n) K) • stdCompleteFlag K n = stdCompleteFlag K n :=
          MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ b.2)
        have h1 : (b : GL (Fin n) K) • p₂.1 = p₁.1 := congrArg Prod.fst hb
        have h2 : (b : GL (Fin n) K) • p₂.2 = p₁.2 := congrArg Prod.snd hb
        exact Prod.ext hbfix (Prod.ext h1 h2))
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂' q₁ q₂ (fun p₁ p₂ hp ↦ by
        obtain ⟨g, hg⟩ := Quotient.exact' hp
        have hgB : g ∈ TauCeti.upperTriangularGroup (Fin n) K := by
          rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff]
          exact congrArg Prod.fst hg
        exact Quotient.sound' (⟨⟨g, hgB⟩, congrArg Prod.snd hg⟩ :
          MulAction.orbitRel (TauCeti.upperTriangularGroup (Fin n) K) _ _ _)) h,
     fun q ↦ Quotient.inductionOn' q fun ⟨F₁, F₂, L⟩ ↦ by
        obtain ⟨g, hg⟩ := exists_gl_smul_stdCompleteFlag F₁
        refine ⟨Quotient.mk'' (g⁻¹ • F₂, g⁻¹ • L), Quotient.sound' (⟨g⁻¹, ?_⟩ :
          MulAction.orbitRel (GL (Fin n) K) _ _ _)⟩
        change (g⁻¹ • F₁, g⁻¹ • F₂, g⁻¹ • L) = (stdCompleteFlag K n, g⁻¹ • F₂, g⁻¹ • L)
        rw [← hg, inv_smul_smul]⟩).symm

/-- Inverse evaluation of `glDiagTripleOrbitEquivBorelFlagProj`:
$B \cdot (F', L) \mapsto G_\Delta \cdot (\mathcal{E}, F', L)$. -/
@[simp, grind =]
theorem glDiagTripleOrbitEquivBorelFlagProj_symm_mk (F' : CompleteFlag K n (Fin n → K))
    (L : Projectivization K (Fin n → K)) :
    (glDiagTripleOrbitEquivBorelFlagProj K).symm (Quotient.mk'' (F', L)) =
      Quotient.mk'' (stdCompleteFlag K n, F', L) := by rfl

/-- Forward evaluation of `glDiagTripleOrbitEquivBorelFlagProj` on a triple starting at
$\mathcal{E}$: $G_\Delta \cdot (\mathcal{E}, F', L) \mapsto B \cdot (F', L)$. -/
@[simp, grind =]
theorem glDiagTripleOrbitEquivBorelFlagProj_mk_std (F' : CompleteFlag K n (Fin n → K))
    (L : Projectivization K (Fin n → K)) :
    glDiagTripleOrbitEquivBorelFlagProj K (Quotient.mk'' (stdCompleteFlag K n, F', L)) =
      Quotient.mk'' (F', L) := by
  rw [← glDiagTripleOrbitEquivBorelFlagProj_symm_mk]
  exact (glDiagTripleOrbitEquivBorelFlagProj K).apply_symm_apply _

/-- The upper-triangular Borel action on the Schubert cell `borelLineOrb K i`. -/
scoped instance instMulActionBorelLineOrb (i : Fin n) :
    MulAction (TauCeti.upperTriangularGroup (Fin n) K) (borelLineOrb K i) where
  smul b L := ⟨b • L.1, by
    have hL : L.1 ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) (stdLine K i) :=
      L.2
    obtain ⟨b', hb'⟩ := MulAction.mem_orbit_iff.1 hL
    exact MulAction.mem_orbit_iff.2 ⟨b * b', by rw [mul_smul, hb']⟩⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

/-- Equation `\label{eq:orbitspacedecomp}`: decomposition of $B \backslash (\mathrm{Fl}_n \times
\mathbb{P}^{n-1})$ as $\coprod_{i \in \mathrm{Fin}\,n} B \backslash (\mathrm{Fl}_n \times
\mathcal{O}_i)$. -/
noncomputable def borelFlagProjOrbitEquivSigma :
    MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K)) ≃
    Σ i : Fin n,
      MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
        (CompleteFlag K n (Fin n → K) × borelLineOrb K i) :=
  (Equiv.ofBijective
    (fun s : Σ i : Fin n,
        MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
          (CompleteFlag K n (Fin n → K) × borelLineOrb K i) ↦
      Quotient.lift
        (fun p : CompleteFlag K n (Fin n → K) × borelLineOrb K s.1 ↦
          (Quotient.mk'' (p.1, p.2.1) :
            MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _))
        (fun p₁ p₂ hrel ↦ by
          obtain ⟨b, hb⟩ := hrel
          dsimp only at hb
          have h1 : b • p₂.1 = p₁.1 := congrArg Prod.fst hb
          have h2 : b • p₂.2.1 = p₁.2.1 :=
            congrArg (fun x : CompleteFlag K n (Fin n → K) × borelLineOrb K s.1 ↦ x.2.1) hb
          exact Quotient.sound' (⟨b, Prod.ext h1 h2⟩ :
            MulAction.orbitRel (TauCeti.upperTriangularGroup (Fin n) K) _ _ _)) s.2)
    ⟨fun ⟨i, q₁⟩ ⟨j, q₂⟩ h ↦ Quotient.inductionOn₂' q₁ q₂ (fun p₁ p₂ hp ↦ by
        obtain ⟨b, hb⟩ := Quotient.exact' hp
        dsimp only at hb
        have h1 : b • p₂.1 = p₁.1 := congrArg Prod.fst hb
        have h2 : b • p₂.2.1 = p₁.2.1 := congrArg Prod.snd hb
        have hij : i = j := by
          by_contra hne
          have hmem : b • p₂.2.1 ∈ borelLineOrb K j := by
            have hp2 : p₂.2.1 ∈
                MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) (stdLine K j) := p₂.2.2
            obtain ⟨b', hb'⟩ := MulAction.mem_orbit_iff.1 hp2
            exact MulAction.mem_orbit_iff.2 ⟨b * b', by rw [mul_smul, hb']⟩
          have hmem' : b • p₂.2.1 ∈ borelLineOrb K i := by rw [h2]; exact p₁.2.2
          exact Set.disjoint_left.1 (pairwise_disjoint_borelLineOrb K hne) hmem' hmem
        subst hij
        refine Sigma.ext rfl (heq_of_eq (Quotient.sound' (⟨b, ?_⟩ :
          MulAction.orbitRel (TauCeti.upperTriangularGroup (Fin n) K) _ _ _)))
        change (b • p₂.1, ⟨b • p₂.2.1, _⟩) = p₁
        exact Prod.ext h1 (Subtype.ext h2)) h,
     fun q ↦ Quotient.inductionOn' q fun ⟨F, L⟩ ↦ by
        have huniv : L ∈ ⋃ i : Fin n, borelLineOrb K i := by
          rw [iUnion_borelLineOrb_eq_univ]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 huniv
        exact ⟨⟨i, Quotient.mk'' (F, ⟨L, hi⟩)⟩, rfl⟩⟩).symm

/-- Inverse evaluation of `borelFlagProjOrbitEquivSigma`. -/
@[simp, grind =]
theorem borelFlagProjOrbitEquivSigma_symm_mk (i : Fin n)
    (F : CompleteFlag K n (Fin n → K)) (L : borelLineOrb K i) :
    (borelFlagProjOrbitEquivSigma K).symm ⟨i, Quotient.mk'' (F, L)⟩ =
      Quotient.mk'' (F, L.1) := by rfl

/-- Forward evaluation of `borelFlagProjOrbitEquivSigma` on `(F, L)` with `L ∈ borelLineOrb K i`. -/
@[simp, grind =]
theorem borelFlagProjOrbitEquivSigma_mk (i : Fin n)
    (F : CompleteFlag K n (Fin n → K)) (L : borelLineOrb K i) :
    borelFlagProjOrbitEquivSigma K (Quotient.mk'' (F, L.1)) = ⟨i, Quotient.mk'' (F, L)⟩ := by
  rw [← borelFlagProjOrbitEquivSigma_symm_mk]
  exact (borelFlagProjOrbitEquivSigma K).apply_symm_apply _

/-- Equation `\label{eq:Sicorres}`: canonical bijection between $B \backslash (\mathrm{Fl}_n \times
\mathcal{O}_i)$ and $S_i \backslash \mathrm{Fl}_n$, sending
$B \cdot (F, [e_i]) \leftrightarrow S_i \cdot F$. -/
noncomputable def borelFlagLineOrbEquivStabOrbit (i : Fin n) :
    MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K) × borelLineOrb K i) ≃
    MulAction.orbitRel.Quotient (borelLineStab K i)
      (CompleteFlag K n (Fin n → K)) :=
  (Equiv.ofBijective
    (Quotient.lift (fun F : CompleteFlag K n (Fin n → K) ↦
        (Quotient.mk'' (F, (⟨stdLine K i, stdLine_mem_borelLineOrb K i⟩ : borelLineOrb K i)) :
          MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _))
      fun F₁ F₂ hrel ↦ by
        obtain ⟨s, hs⟩ := hrel
        dsimp only at hs
        refine Quotient.sound' (⟨⟨s.1, s.2.1⟩, ?_⟩ :
          MulAction.orbitRel (TauCeti.upperTriangularGroup (Fin n) K) _ _ _)
        refine Prod.ext hs (Subtype.ext ?_)
        exact MulAction.mem_stabilizer_iff.1 s.2.2)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂' q₁ q₂ (fun F₁ F₂ hF ↦ by
        obtain ⟨b, hb⟩ := Quotient.exact' hF
        dsimp only at hb
        have h1 : (b : GL (Fin n) K) • F₂ = F₁ := congrArg Prod.fst hb
        have h2 : (b : GL (Fin n) K) • stdLine K i = stdLine K i :=
          congrArg (fun x : CompleteFlag K n (Fin n → K) × borelLineOrb K i ↦ x.2.1) hb
        have hstab : (b : GL (Fin n) K) ∈ borelLineStab K i :=
          ⟨b.2, MulAction.mem_stabilizer_iff.2 h2⟩
        exact Quotient.sound' (⟨⟨b.1, hstab⟩, h1⟩ :
          MulAction.orbitRel (borelLineStab K i) _ _ _)) h,
     fun q ↦ Quotient.inductionOn' q fun ⟨F, ⟨L, hL⟩⟩ ↦ by
        obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hL
        refine ⟨Quotient.mk'' (b⁻¹ • F), Quotient.sound' (⟨b⁻¹, ?_⟩ :
          MulAction.orbitRel (TauCeti.upperTriangularGroup (Fin n) K) _ _ _)⟩
        refine Prod.ext rfl (Subtype.ext ?_)
        change b⁻¹ • L = stdLine K i
        rw [← hb, inv_smul_smul]⟩).symm

/-- Inverse evaluation of `borelFlagLineOrbEquivStabOrbit`:
$S_i \cdot F \mapsto B \cdot (F, [e_i])$. -/
@[simp, grind =]
theorem borelFlagLineOrbEquivStabOrbit_symm_mk (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    (borelFlagLineOrbEquivStabOrbit K i).symm (Quotient.mk'' F) =
      Quotient.mk'' (F, (⟨stdLine K i, stdLine_mem_borelLineOrb K i⟩ : borelLineOrb K i)) := by rfl

/-- Forward evaluation of `borelFlagLineOrbEquivStabOrbit` at $[e_i]$:
$B \cdot (F, [e_i]) \mapsto S_i \cdot F$. -/
@[simp, grind =]
theorem borelFlagLineOrbEquivStabOrbit_mk_stdLine (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    borelFlagLineOrbEquivStabOrbit K i
        (Quotient.mk'' (F, (⟨stdLine K i, stdLine_mem_borelLineOrb K i⟩ : borelLineOrb K i))) =
      Quotient.mk'' F := by
  rw [← borelFlagLineOrbEquivStabOrbit_symm_mk]
  exact (borelFlagLineOrbEquivStabOrbit K i).apply_symm_apply _

/-- Equation `\label{eq:allthecorres}`: the composite bijection
$\coprod_{i \in \mathrm{Fin}\,n} S_i \backslash \mathrm{Fl}_n \xrightarrow{\sim}
G_\Delta \backslash (\mathrm{Fl}_n \times \mathrm{Fl}_n \times \mathbb{P}^{n-1})$. -/
noncomputable def sigmaStabOrbitEquivGLDiagTripleOrbit :
    (Σ i : Fin n, MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) ≃
      MulAction.orbitRel.Quotient (GL (Fin n) K)
        (CompleteFlag K n (Fin n → K) × CompleteFlag K n (Fin n → K) ×
          Projectivization K (Fin n → K)) :=
  (Equiv.sigmaCongrRight fun i ↦ (borelFlagLineOrbEquivStabOrbit K i).symm).trans
    ((borelFlagProjOrbitEquivSigma K).symm.trans (glDiagTripleOrbitEquivBorelFlagProj K).symm)

/-- Forward evaluation of `sigmaStabOrbitEquivGLDiagTripleOrbit`:
$(i, S_i \cdot F) \mapsto G_\Delta \cdot (\mathcal{E}, F, [e_i])$. -/
@[simp, grind =]
theorem sigmaStabOrbitEquivGLDiagTripleOrbit_mk (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    sigmaStabOrbitEquivGLDiagTripleOrbit K ⟨i, Quotient.mk'' F⟩ =
      Quotient.mk'' (stdCompleteFlag K n, F, stdLine K i) := by
  change (glDiagTripleOrbitEquivBorelFlagProj K).symm
      ((borelFlagProjOrbitEquivSigma K).symm
        ⟨i, (borelFlagLineOrbEquivStabOrbit K i).symm (Quotient.mk'' F)⟩) = _
  rw [borelFlagLineOrbEquivStabOrbit_symm_mk, borelFlagProjOrbitEquivSigma_symm_mk,
    glDiagTripleOrbitEquivBorelFlagProj_symm_mk]

/-- Inverse evaluation of `sigmaStabOrbitEquivGLDiagTripleOrbit` on $(\mathcal{E}, F, [e_i])$. -/
@[simp, grind =]
theorem sigmaStabOrbitEquivGLDiagTripleOrbit_symm_mk_std (i : Fin n)
    (F : CompleteFlag K n (Fin n → K)) :
    (sigmaStabOrbitEquivGLDiagTripleOrbit K).symm
        (Quotient.mk'' (stdCompleteFlag K n, F, stdLine K i)) =
      ⟨i, Quotient.mk'' F⟩ := by
  rw [← sigmaStabOrbitEquivGLDiagTripleOrbit_mk]
  exact (sigmaStabOrbitEquivGLDiagTripleOrbit K).symm_apply_apply _

end OrbitCorrespondences

end Papers.arxiv_2502_10912
