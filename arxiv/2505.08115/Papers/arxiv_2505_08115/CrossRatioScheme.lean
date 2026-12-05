module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Invariant-Based
   Cryptography: Toward a General Framework", arXiv:2505.08115,
   https://arxiv.org/abs/2505.08115. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Field.LinearFractional

/-!
# Symmetric Cross-Ratio Scheme, Algebraic Extensions, and Cross-Ratio Puzzles

This module formalizes the algebraic and projective-geometric constructions of Section 3
("Symmetric Cross-Ratio Scheme", `main.tex:257-368`), Section 4 ("Extension to Finite Fields and
Algebraic Structures", `main.tex:400-460`), and Section 6 ("Invariant-Based Puzzles and Constraint
Embedding", `main.tex:561-588`) of Stanislav Semenov, *Invariant-Based Cryptography: Toward a
General Framework* (`arXiv:2505.08115`).

It builds directly on the canonical projective-line cross ratio `OnePoint.crossRatio` and the
`PGL(2, K)` Möbius action from `TauCeti.Topology.Compactification.OnePoint.CrossRatio`.

## Main definitions

* `Papers.arxiv_2505_08115.affineCR`: the affine cross-ratio
  `CR(z₁, z₂; z₃, z₄) = (z₁ - z₃)(z₂ - z₄) / ((z₁ - z₄)(z₂ - z₃))` (`main.tex:275`).
* `Papers.arxiv_2505_08115.projectiveCR`: the projective cross-ratio on `OnePoint K`, directly
  defined via `OnePoint.crossRatio z₂ z₃ z₁ z₄` so that it agrees with `affineCR` on finite points.
* `Papers.arxiv_2505_08115.recoverZ4`: Bob's rational linear recovery formula
  (`main.tex:329-334`).
* `Papers.arxiv_2505_08115.CrossRatioScheme`: the Section 3 symmetric cross-ratio scheme with
  optional `PGL(2, K)` masking and optional integrity tag (`main.tex:265-367`).
* `Papers.arxiv_2505_08115.ringCrossRatioRel` and `Papers.arxiv_2505_08115.ringRecoverZ4`:
  Section 4 commutative-ring generalization (composite modular rings `ZMod M`, coordinate algebras)
  where division is replaced by invertibility (`Rˣ`).
* `Papers.arxiv_2505_08115.CrossRatioPuzzleSolution`: Section 6 cross-ratio puzzle combining
  `CR(z₁, z₂; z₃, z₄) = I` with the external constraint `z₃ ^ z₄.val = k` (`main.tex:565-577`).

## Main results

* `Papers.arxiv_2505_08115.projectiveCR_coe`: agreement of `projectiveCR` and `affineCR` on
  finite points.
* `Papers.arxiv_2505_08115.projectiveCR_smul` and
  `Papers.arxiv_2505_08115.affineCR_mobius_invariance`: exact `PGL(2, K)` and fractional linear
  invariance of the cross-ratio (`main.tex:350-354`).
* `Papers.arxiv_2505_08115.affineCR_recoverZ4` and
  `Papers.arxiv_2505_08115.affineCR_eq_iff_eq_recoverZ4`: exact correctness and uniqueness of
  Bob's recovery formula (`main.tex:293-297, 323-336`).
* `Papers.arxiv_2505_08115.existsUnique_projectiveCR_eq`: projective uniqueness on `OnePoint K`.
* `Papers.arxiv_2505_08115.CrossRatioScheme.correctness_projective` and
  `Papers.arxiv_2505_08115.CrossRatioScheme.correctness_affine`: end-to-end correctness of
  Alice's generation, `PGL(2, K)` masking, integrity verification, and Bob's recovery.
* `Papers.arxiv_2505_08115.ringCrossRatioRel_iff_eq_ringRecoverZ4` and
  `Papers.arxiv_2505_08115.finiteFieldExtension_recoverZ4`: Section 4 generalizations to
  commutative rings and finite fields `𝔽_p[X] / (f)`.
* `Papers.arxiv_2505_08115.crossRatioPuzzle_iff_univariate`: Section 6 reduction of the
  cross-ratio puzzle to a univariate constraint in `z₃`.
-/

public section

namespace Papers.arxiv_2505_08115

open scoped MatrixGroups OnePoint

section CrossRatioAlgebra

variable {K : Type*} [Field K]

/-- The paper's canonical affine cross-ratio formula (`main.tex:275`):
`CR(z₁, z₂; z₃, z₄) = (z₁ - z₃)(z₂ - z₄) / ((z₁ - z₄)(z₂ - z₃))`. -/
def affineCR (z₁ z₂ z₃ z₄ : K) : K :=
  (z₁ - z₃) * (z₂ - z₄) / ((z₁ - z₄) * (z₂ - z₃))

/-- The projective cross-ratio on `OnePoint K = K ∪ {∞}` matching the paper's ordering
`CR(z₁, z₂; z₃, z₄)` (`main.tex:275, 348`), defined directly via `OnePoint.crossRatio`. -/
noncomputable def projectiveCR [DecidableEq K] (z₁ z₂ z₃ z₄ : OnePoint K) : OnePoint K :=
  OnePoint.crossRatio z₂ z₃ z₁ z₄

/-- Normalization of `projectiveCR` at `(∞, 0, 1)`: `projectiveCR ∞ 0 1 z = z`. -/
theorem projectiveCR_infty_zero_one [DecidableEq K] (z : OnePoint K) :
    projectiveCR (∞ : OnePoint K) ((0 : K) : OnePoint K) ((1 : K) : OnePoint K) z = z :=
  OnePoint.crossRatio_zero_one_infty z

/-- On finite points with `z₁, z₂, z₃` pairwise distinct and `z₄ ≠ z₁`, `projectiveCR` agrees
exactly with `affineCR`. -/
theorem projectiveCR_coe [DecidableEq K] {z₁ z₂ z₃ z₄ : K}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) (h41 : z₄ ≠ z₁) :
    projectiveCR (z₁ : OnePoint K) z₂ z₃ z₄ = ((affineCR z₁ z₂ z₃ z₄ : K) : OnePoint K) := by
  rw [projectiveCR, OnePoint.crossRatio_coe h23 h12.symm h13.symm h41]
  congr 1
  rw [affineCR]
  have hnum : (z₄ - z₂) * (z₃ - z₁) = (z₁ - z₃) * (z₂ - z₄) := by ring
  have hden : (z₄ - z₁) * (z₃ - z₂) = (z₁ - z₄) * (z₂ - z₃) := by ring
  rw [hnum, hden]

/-- On three distinct finite points and `∞`, `projectiveCR z₁ z₂ z₃ ∞ = (z₁ - z₃) / (z₂ - z₃)`. -/
theorem projectiveCR_coe_infty [DecidableEq K] {z₁ z₂ z₃ : K}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    projectiveCR (z₁ : OnePoint K) z₂ z₃ ∞ = (((z₁ - z₃) / (z₂ - z₃) : K) : OnePoint K) := by
  rw [projectiveCR, OnePoint.crossRatio_coe_coe_coe_infty h23 h12.symm h13.symm]
  congr 1
  have hnum : z₃ - z₁ = -(z₁ - z₃) := by ring
  have hden : z₃ - z₂ = -(z₂ - z₃) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- **Projective invariance of the cross-ratio under `PGL(2, K)` (`main.tex:350-354, 388-391`)**:
every Möbius transformation `g ∈ PGL(2, K)` preserves `projectiveCR`. -/
theorem projectiveCR_smul [DecidableEq K] (g : PGL(2, K)) (z₁ z₂ z₃ z₄ : OnePoint K) :
    projectiveCR (g • z₁) (g • z₂) (g • z₃) (g • z₄) = projectiveCR z₁ z₂ z₃ z₄ :=
  OnePoint.crossRatio_smul g z₂ z₃ z₁ z₄

/-- Projective invariance of `projectiveCR` under `GL(2, K)`. -/
theorem projectiveCR_gl_smul [DecidableEq K] (g : GL (Fin 2) K) (z₁ z₂ z₃ z₄ : OnePoint K) :
    projectiveCR (g • z₁) (g • z₂) (g • z₃) (g • z₄) = projectiveCR z₁ z₂ z₃ z₄ :=
  OnePoint.crossRatio_gl_smul g z₂ z₃ z₁ z₄

/-- Fractional linear (Möbius) evaluation `f(z) = (a z + b) / (c z + d)` on affine points
(`main.tex:272, 345`). -/
def mobiusEval (a b c d z : K) : K :=
  (a * z + b) / (c * z + d)

/-- Scaling all four coefficients of a Möbius transformation by a nonzero scalar `λ` leaves the
map unchanged (`main.tex:348`). -/
theorem mobiusEval_scale {a b c d lam : K} (hlam : lam ≠ 0) (z : K) :
    mobiusEval (lam * a) (lam * b) (lam * c) (lam * d) z = mobiusEval a b c d z := by
  unfold mobiusEval
  have hnum : lam * a * z + lam * b = lam * (a * z + b) := by ring
  have hden : lam * c * z + lam * d = lam * (c * z + d) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hlam]

/-- **Affine Möbius invariance of `affineCR` (`main.tex:345, 352`)**: any fractional linear map
`f(z) = (a z + b) / (c z + d)` with `a d - b c ≠ 0` and nonvanishing denominators preserves
`affineCR`. -/
theorem affineCR_mobius_invariance {a b c d z₁ z₂ z₃ z₄ : K}
    (hdet : a * d - b * c ≠ 0)
    (hd₁ : c * z₁ + d ≠ 0) (hd₂ : c * z₂ + d ≠ 0)
    (hd₃ : c * z₃ + d ≠ 0) (hd₄ : c * z₄ + d ≠ 0) :
    affineCR (mobiusEval a b c d z₁) (mobiusEval a b c d z₂)
      (mobiusEval a b c d z₃) (mobiusEval a b c d z₄) = affineCR z₁ z₂ z₃ z₄ := by
  let S : Set K := { z | c * z + d ≠ 0 }
  exact TauCeti.crossRatio_comp_eq_of_sub_eq_div
    (φ := mobiusEval a b c d) (d := fun z ↦ c * z + d) (κ := a * d - b * c) (S := S)
    hdet (fun _ ht ↦ ht)
    (fun s hs t ht ↦ TauCeti.moebius_sub_moebius ht hs)
    hd₁ hd₂ hd₃ hd₄

/-! ### Bob's recovery formula and uniqueness (`main.tex:293-297, 323-336`) -/

/-- Bob's rational linear recovery formula for `z₄` (`main.tex:329-334`):
`z₄ = ((z₁ - z₃) z₂ - I (z₂ - z₃) z₁) / ((z₁ - z₃) - I (z₂ - z₃))`. -/
def recoverZ4 (z₁ z₂ z₃ I : K) : K :=
  ((z₁ - z₃) * z₂ - I * (z₂ - z₃) * z₁) / ((z₁ - z₃) - I * (z₂ - z₃))

/-- When `z₁, z₂, z₃` are distinct and the recovery denominator is nonzero, `recoverZ4` never
collides with `z₁`, so the cross-ratio denominator `z₁ - z₄` is nonzero. -/
theorem recoverZ4_ne_z1 {z₁ z₂ z₃ I : K}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (hden : (z₁ - z₃) - I * (z₂ - z₃) ≠ 0) :
    recoverZ4 z₁ z₂ z₃ I ≠ z₁ := by
  intro heq
  rw [recoverZ4, div_eq_iff hden] at heq
  have hprod : (z₁ - z₃) * (z₂ - z₁) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hprod with h | h
  · exact h13 (sub_eq_zero.mp h)
  · exact h12 (sub_eq_zero.mp h).symm

/-- When `I ≠ 0`, `recoverZ4` never collides with `z₂`. -/
theorem recoverZ4_ne_z2 {z₁ z₂ z₃ I : K}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (hI : I ≠ 0)
    (hden : (z₁ - z₃) - I * (z₂ - z₃) ≠ 0) :
    recoverZ4 z₁ z₂ z₃ I ≠ z₂ := by
  intro heq
  rw [recoverZ4, div_eq_iff hden] at heq
  have hprod : I * (z₂ - z₃) * (z₂ - z₁) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with hI0 | h23'
    · exact hI hI0
    · exact h23 (sub_eq_zero.mp h23')
  · exact h12 (sub_eq_zero.mp h).symm

/-- When `I ≠ 1`, `recoverZ4` never collides with `z₃`. -/
theorem recoverZ4_ne_z3 {z₁ z₂ z₃ I : K}
    (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) (hI1 : I ≠ 1)
    (hden : (z₁ - z₃) - I * (z₂ - z₃) ≠ 0) :
    recoverZ4 z₁ z₂ z₃ I ≠ z₃ := by
  intro heq
  rw [recoverZ4, div_eq_iff hden] at heq
  have hprod : (1 - I) * (z₁ - z₃) * (z₂ - z₃) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h1I | h13'
    · exact hI1 (sub_eq_zero.mp h1I).symm
    · exact h13 (sub_eq_zero.mp h13')
  · exact h23 (sub_eq_zero.mp h)

/-- **Correctness of Bob's recovery formula (`main.tex:323-336`)**: substituting `z₄ = recoverZ4`
into `affineCR` recovers the invariant `I` identically. -/
theorem affineCR_recoverZ4 {z₁ z₂ z₃ I : K}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hden : (z₁ - z₃) - I * (z₂ - z₃) ≠ 0) :
    affineCR z₁ z₂ z₃ (recoverZ4 z₁ z₂ z₃ I) = I := by
  have h41 : recoverZ4 z₁ z₂ z₃ I ≠ z₁ := recoverZ4_ne_z1 h12 h13 hden
  have h14 : z₁ - recoverZ4 z₁ z₂ z₃ I ≠ 0 := sub_ne_zero.mpr h41.symm
  have h23' : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
  rw [affineCR, div_eq_iff (mul_ne_zero h14 h23')]
  unfold recoverZ4
  field_simp [hden]
  ring

/-- **Exact uniqueness of affine cross-ratio recovery (`main.tex:293-297, 323-336`)**: for pairwise
distinct `z₁, z₂, z₃` with invertible recovery denominator and any `z₄ ≠ z₁`, the cross-ratio
equation `CR(z₁, z₂; z₃, z₄) = I` holds if and only if `z₄ = recoverZ4 z₁ z₂ z₃ I`. -/
theorem affineCR_eq_iff_eq_recoverZ4 {z₁ z₂ z₃ z₄ I : K}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hden : (z₁ - z₃) - I * (z₂ - z₃) ≠ 0) (h41 : z₄ ≠ z₁) :
    affineCR z₁ z₂ z₃ z₄ = I ↔ z₄ = recoverZ4 z₁ z₂ z₃ I := by
  constructor
  · intro hCR
    have h14 : z₁ - z₄ ≠ 0 := sub_ne_zero.mpr h41.symm
    have h23' : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
    rw [affineCR, div_eq_iff (mul_ne_zero h14 h23')] at hCR
    rw [recoverZ4, eq_div_iff hden]
    linear_combination -hCR
  · rintro rfl
    exact affineCR_recoverZ4 h12 h13 h23 hden

/-- **Projective existence and uniqueness**: on `OnePoint K`, for any three pairwise distinct
points `z₁, z₂, z₃` and any target value `I : OnePoint K`, there is a unique `z₄ : OnePoint K`
such that `projectiveCR z₁ z₂ z₃ z₄ = I`. -/
theorem existsUnique_projectiveCR_eq [DecidableEq K] {z₁ z₂ z₃ : OnePoint K}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) (I : OnePoint K) :
    ∃! z₄ : OnePoint K, projectiveCR z₁ z₂ z₃ z₄ = I :=
  (OnePoint.crossRatio_bijective ⟨h23, h12.symm, h13.symm⟩).existsUnique I

/-- Exact characterization of when the unique projective solution `z₄ ∈ OnePoint K` to
`projectiveCR z₁ z₂ z₃ z₄ = I` (for distinct finite `z₁, z₂, z₃` and finite `I`) is finite:
precisely when Bob's denominator `(z₁ - z₃) - I * (z₂ - z₃)` is nonzero (`main.tex:335`). -/
theorem exists_affine_projectiveCR_eq_iff [DecidableEq K] {z₁ z₂ z₃ I : K}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    (∃ z₄ : K, projectiveCR (z₁ : OnePoint K) z₂ z₃ z₄ = (I : OnePoint K)) ↔
      (z₁ - z₃) - I * (z₂ - z₃) ≠ 0 := by
  constructor
  · rintro ⟨z₄, hz₄⟩ hden
    have hI : I = (z₁ - z₃) / (z₂ - z₃) := by
      have h23' : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
      rw [eq_div_iff h23']
      linear_combination -hden
    have hinf : projectiveCR (z₁ : OnePoint K) z₂ z₃ ∞ = (I : OnePoint K) := by
      rw [projectiveCR_coe_infty h12 h13 h23, hI]
    have huniq := (existsUnique_projectiveCR_eq (K := K)
      (OnePoint.coe_injective.ne h12) (OnePoint.coe_injective.ne h13)
      (OnePoint.coe_injective.ne h23) (I : OnePoint K)).unique hz₄ hinf
    exact OnePoint.coe_ne_infty z₄ huniq
  · intro hden
    refine ⟨recoverZ4 z₁ z₂ z₃ I, ?_⟩
    rw [projectiveCR_coe h12 h13 h23 (recoverZ4_ne_z1 h12 h13 hden),
      affineCR_recoverZ4 h12 h13 h23 hden]

end CrossRatioAlgebra

/-! ### Section 3: Symmetric Cross-Ratio Scheme (`main.tex:265-367`) -/

section CrossRatioProtocol

/-- Public parameters of the Section 3 symmetric cross-ratio scheme over a field `K`
(`main.tex:265-279, 340-367`). In the prime-field instantiation, `K = ZMod M` (`[Fact M.Prime]`),
and setting `maskMap S z = 1` recovers the unmasked variant. -/
@[ext]
structure CrossRatioScheme (Secret Nonce K : Type*) [Field K] [DecidableEq K] where
  /-- Session invariant derivation `I = H(S, z) ∈ Kˣ` (`main.tex:271, 288`). -/
  hashInv : Secret → Nonce → Kˣ
  /-- Shared projective masking transformation `f ∈ PGL(2, K)` derived from `(S, z)`
  (`main.tex:272, 356-360`). -/
  maskMap : Secret → Nonce → PGL(2, K)
  /-- Optional integrity binding hash `H_check = H(S, z, z̃₁, z̃₂, z̃₃)` (`main.tex:362-367`). -/
  hashCheck : Secret → Nonce → (Fin 3 → OnePoint K) → K

/-- A message `⟨z̃₁, z̃₂, z̃₃, z⟩` (with optional integrity tag `H_check`) transmitted from Alice to
Bob in the Section 3 cross-ratio scheme (`main.tex:304-307, 362-367`). -/
@[ext]
structure CrossRatioMessage (Nonce K : Type*) where
  /-- Masked triple `(z̃₁, z̃₂, z̃₃)` on `OnePoint K`. -/
  maskedTriple : Fin 3 → OnePoint K
  /-- Session nonce `z`. -/
  z : Nonce
  /-- Optional integrity binding tag `H_check`. -/
  hCheck : Option K

variable {Secret Nonce K : Type*} [Field K] [DecidableEq K]

/-- Alice's message generation (`main.tex:281-308, 362-367`): masks the triple `(z₁, z₂, z₃)` by
`f = maskMap S z` and optionally attaches `H_check`. -/
def CrossRatioScheme.aliceGenerate (scheme : CrossRatioScheme Secret Nonce K)
    (S : Secret) (z : Nonce) (triple : Fin 3 → OnePoint K) (includeCheck : Bool) :
    CrossRatioMessage Nonce K :=
  let masked : Fin 3 → OnePoint K := fun j ↦ scheme.maskMap S z • triple j
  { maskedTriple := masked
    z := z
    hCheck := if includeCheck then some (scheme.hashCheck S z masked) else none }

/-- Bob's optional integrity check (`main.tex:362-367`). -/
def CrossRatioScheme.bobIntegrityValid (scheme : CrossRatioScheme Secret Nonce K)
    (S : Secret) (msg : CrossRatioMessage Nonce K) : Prop :=
  match msg.hCheck with
  | none => True
  | some tag => scheme.hashCheck S msg.z msg.maskedTriple = tag

/-- Bob's unmasking step `zⱼ = f⁻¹ • z̃ⱼ` (`main.tex:318-321`). -/
def CrossRatioScheme.bobUnmask (scheme : CrossRatioScheme Secret Nonce K)
    (S : Secret) (msg : CrossRatioMessage Nonce K) : Fin 3 → OnePoint K :=
  fun j ↦ (scheme.maskMap S msg.z)⁻¹ • msg.maskedTriple j

/-- Bob's affine recovery of `z₄` from unmasked finite points (`main.tex:323-336`). -/
def CrossRatioScheme.bobRecoverAffine (scheme : CrossRatioScheme Secret Nonce K)
    (S : Secret) (z : Nonce) (z₁ z₂ z₃ : K) : K :=
  recoverZ4 z₁ z₂ z₃ (scheme.hashInv S z : K)

/-- **Projective correctness of the Section 3 cross-ratio scheme (`main.tex:281-367`)**: for any
pairwise distinct triple `(z₁, z₂, z₃)` and hidden point `z₄` satisfying `CR(z₁, z₂; z₃, z₄) = I`,
Alice's masked message passes Bob's integrity check, Bob's unmasking recovers the exact triple
`(z₁, z₂, z₃)`, and `z₄` is the unique point of `OnePoint K` matching the session invariant `I`
(both on the unmasked and on the masked points). -/
theorem CrossRatioScheme.correctness_projective (scheme : CrossRatioScheme Secret Nonce K)
    (S : Secret) (z : Nonce) (triple : Fin 3 ↪ OnePoint K) (z₄ : OnePoint K)
    (hCR : projectiveCR (triple 0) (triple 1) (triple 2) z₄ =
      ((scheme.hashInv S z : K) : OnePoint K))
    (includeCheck : Bool) :
    let msg := scheme.aliceGenerate S z triple includeCheck
    scheme.bobIntegrityValid S msg ∧
      scheme.bobUnmask S msg = triple ∧
      (∀ w : OnePoint K,
        projectiveCR (scheme.bobUnmask S msg 0) (scheme.bobUnmask S msg 1)
          (scheme.bobUnmask S msg 2) w = ((scheme.hashInv S z : K) : OnePoint K) ↔ w = z₄) := by
  have hunmask : scheme.bobUnmask S (scheme.aliceGenerate S z triple includeCheck) = triple := by
    funext j
    simp [aliceGenerate, bobUnmask, inv_smul_smul]
  refine ⟨?_, hunmask, ?_⟩
  · cases includeCheck <;> simp [aliceGenerate, bobIntegrityValid]
  · intro w
    rw [hunmask]
    have huniq := existsUnique_projectiveCR_eq
      (triple.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (triple.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (triple.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      ((scheme.hashInv S z : K) : OnePoint K)
    exact ⟨fun hw ↦ huniq.unique hw hCR, fun hw ↦ hw ▸ hCR⟩

/-- **Affine correctness of the Section 3 cross-ratio scheme (`main.tex:281-338`)**: given pairwise
distinct `z₁, z₂, z₃ ∈ K` with nonzero recovery denominator and `z₄ ∈ K` (`z₄ ≠ z₁`) satisfying
`affineCR z₁ z₂ z₃ z₄ = I`, Bob verifies integrity, unmasks Alice's message back to `(z₁, z₂, z₃)`,
and computes `bobRecoverAffine` to recover `z₄` exactly. -/
theorem CrossRatioScheme.correctness_affine (scheme : CrossRatioScheme Secret Nonce K)
    (S : Secret) (z : Nonce) {z₁ z₂ z₃ z₄ : K}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) (h41 : z₄ ≠ z₁)
    (hden : (z₁ - z₃) - (scheme.hashInv S z : K) * (z₂ - z₃) ≠ 0)
    (hCR : affineCR z₁ z₂ z₃ z₄ = (scheme.hashInv S z : K))
    (includeCheck : Bool) :
    let triple : Fin 3 → OnePoint K := ![(z₁ : OnePoint K), z₂, z₃]
    let msg := scheme.aliceGenerate S z triple includeCheck
    scheme.bobIntegrityValid S msg ∧
      scheme.bobUnmask S msg = triple ∧
      scheme.bobRecoverAffine S z z₁ z₂ z₃ = z₄ := by
  refine ⟨?_, ?_, ?_⟩
  · cases includeCheck <;> simp [aliceGenerate, bobIntegrityValid]
  · funext j
    simp [aliceGenerate, bobUnmask, inv_smul_smul]
  · exact ((affineCR_eq_iff_eq_recoverZ4 h12 h13 h23 hden h41).mp hCR).symm

end CrossRatioProtocol

/-! ### Section 4: Extension to Commutative Rings and Finite Fields (`main.tex:400-460`) -/

section AlgebraicExtensions

/-- Cross-ratio relation over an arbitrary commutative ring `R` (composite modular rings `ZMod M`,
coordinate algebras `𝔽_p[x₁, ..., x_n] / I`, `main.tex:405, 439-455`) expressed without division.
-/
def ringCrossRatioRel {R : Type*} [CommRing R] (z₁ z₂ z₃ z₄ I : R) : Prop :=
  (z₁ - z₃) * (z₂ - z₄) = I * ((z₁ - z₄) * (z₂ - z₃))

/-- Recovery of `z₄` over any commutative ring `R` given an explicit unit `u : Rˣ` witnessing
invertibility of `(z₁ - z₃) - I * (z₂ - z₃)` (`main.tex:450-455`). -/
def ringRecoverZ4 {R : Type*} [CommRing R] (z₁ z₂ z₃ I : R) (u : Rˣ) : R :=
  ((z₁ - z₃) * z₂ - I * (z₂ - z₃) * z₁) * (u⁻¹ : Rˣ)

/-- **Section 4 commutative-ring recovery equivalence (`main.tex:405, 450-455`)**: over ANY
commutative ring `R`, whenever `(z₁ - z₃) - I * (z₂ - z₃)` is a unit `u : Rˣ`, the cross-ratio
relation holds if and only if `z₄ = ringRecoverZ4 z₁ z₂ z₃ I u`. -/
theorem ringCrossRatioRel_iff_eq_ringRecoverZ4 {R : Type*} [CommRing R]
    {z₁ z₂ z₃ z₄ I : R} {u : Rˣ}
    (hu : (u : R) = (z₁ - z₃) - I * (z₂ - z₃)) :
    ringCrossRatioRel z₁ z₂ z₃ z₄ I ↔ z₄ = ringRecoverZ4 z₁ z₂ z₃ I u := by
  have hlin : z₄ * (u : R) - ((z₁ - z₃) * z₂ - I * (z₂ - z₃) * z₁) =
      I * ((z₁ - z₄) * (z₂ - z₃)) - (z₁ - z₃) * (z₂ - z₄) := by
    rw [hu]
    ring
  constructor
  · intro hrel
    have hz : z₄ * (u : R) = (z₁ - z₃) * z₂ - I * (z₂ - z₃) * z₁ := by
      unfold ringCrossRatioRel at hrel
      linear_combination hlin - hrel
    rw [ringRecoverZ4, ← hz, mul_assoc]
    simp
  · rintro rfl
    have hz : ringRecoverZ4 z₁ z₂ z₃ I u * (u : R) =
        (z₁ - z₃) * z₂ - I * (z₂ - z₃) * z₁ := by
      rw [ringRecoverZ4, mul_assoc]
      simp
    unfold ringCrossRatioRel
    linear_combination hlin - hz

/-- **Section 4 finite-field extension instantiation (`main.tex:410-418`)**: for a prime `p` and an
irreducible polynomial `f ∈ (ZMod p)[X]`, the quotient field `AdjoinRoot f ≅ 𝔽_p[x] / (f(x))`
supports the exact affine cross-ratio recovery formula and uniqueness equivalence. -/
theorem finiteFieldExtension_recoverZ4 (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] {z₁ z₂ z₃ z₄ I : AdjoinRoot f}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) (h41 : z₄ ≠ z₁)
    (hden : (z₁ - z₃) - I * (z₂ - z₃) ≠ 0) :
    affineCR z₁ z₂ z₃ z₄ = I ↔ z₄ = recoverZ4 z₁ z₂ z₃ I :=
  affineCR_eq_iff_eq_recoverZ4 h12 h13 h23 hden h41

end AlgebraicExtensions

/-! ### Section 6: Invariant-Based Puzzles and Constraint Embedding (`main.tex:561-588`) -/

section CrossRatioPuzzle

/-- A solution `(z₃, z₄)` to the Section 6 cross-ratio puzzle over `ZMod M` (`main.tex:565-577`):
given known `z₁, z₂ ∈ ZMod M`, `I ∈ (ZMod M)ˣ`, and target `k ∈ ZMod M`, find `(z₃, z₄)` such that
`z₁, z₂, z₃` are distinct, `z₄ ≠ z₁`, `CR(z₁, z₂; z₃, z₄) = I`, and `z₃ ^ z₄.val = k`. -/
def CrossRatioPuzzleSolution (M : ℕ) [Fact M.Prime]
    (z₁ z₂ : ZMod M) (I : (ZMod M)ˣ) (k z₃ z₄ : ZMod M) : Prop :=
  z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ z₄ ≠ z₁ ∧
    affineCR z₁ z₂ z₃ z₄ = (I : ZMod M) ∧ z₃ ^ z₄.val = k

/-- **Reduction of the Section 6 cross-ratio puzzle**: whenever `(z₁ - z₃) - I * (z₂ - z₃) ≠ 0`,
solving the two-variable puzzle `(z₃, z₄)` reduces equivalently to finding `z₃` satisfying the
single-variable constraint `z₃ ^ (recoverZ4 z₁ z₂ z₃ I).val = k` with `z₄ = recoverZ4 z₁ z₂ z₃ I`.
-/
theorem crossRatioPuzzle_iff_univariate {M : ℕ} [Fact M.Prime]
    {z₁ z₂ : ZMod M} {I : (ZMod M)ˣ} {k z₃ z₄ : ZMod M}
    (hden : (z₁ - z₃) - (I : ZMod M) * (z₂ - z₃) ≠ 0) :
    CrossRatioPuzzleSolution M z₁ z₂ I k z₃ z₄ ↔
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
        z₄ = recoverZ4 z₁ z₂ z₃ (I : ZMod M) ∧
        z₃ ^ (recoverZ4 z₁ z₂ z₃ (I : ZMod M)).val = k := by
  constructor
  · rintro ⟨h12, h13, h23, h41, hCR, hpow⟩
    have hz4 : z₄ = recoverZ4 z₁ z₂ z₃ (I : ZMod M) :=
      (affineCR_eq_iff_eq_recoverZ4 h12 h13 h23 hden h41).mp hCR
    exact ⟨h12, h13, h23, hz4, hz4 ▸ hpow⟩
  · rintro ⟨h12, h13, h23, rfl, hpow⟩
    exact ⟨h12, h13, h23, recoverZ4_ne_z1 h12 h13 hden,
      affineCR_recoverZ4 h12 h13 h23 hden, hpow⟩

/-- Concrete non-degenerate witness for the Section 3 cross-ratio scheme over `ZMod 7` with
nontrivial invariant `I = 3`, nontrivial `PGL(2, ZMod 7)` masking, and four distinct finite points.
-/
theorem crossRatioScheme_nonvacuity_zmod7 :
    ∃ (_ : Fact (Nat.Prime 7))
      (scheme : CrossRatioScheme (ZMod 7) (ZMod 7) (ZMod 7))
      (S z z₁ z₂ z₃ z₄ : ZMod 7),
      (scheme.hashInv S z : ZMod 7) ≠ 1 ∧
      scheme.maskMap S z ≠ 1 ∧
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ z₄ ≠ z₁ ∧ z₄ ≠ z₂ ∧ z₄ ≠ z₃ ∧
      affineCR z₁ z₂ z₃ z₄ = (scheme.hashInv S z : ZMod 7) ∧
      scheme.bobRecoverAffine S z z₁ z₂ z₃ = z₄ := by
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  have h02 : (0 : ZMod 7) ≠ 2 := by decide
  have h12 : (1 : ZMod 7) ≠ 2 := by decide
  have h30 : (3 : ZMod 7) ≠ 0 := by decide
  have h31 : (3 : ZMod 7) ≠ 1 := by decide
  have h10 : (1 : ZMod 7) ≠ 0 := by decide
  let I : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
  have hden : ((0 : ZMod 7) - 2) - (I : ZMod 7) * (1 - 2) ≠ 0 := by decide
  let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
  have hdet : Matrix.det M ≠ 0 := by
    simp [M, Matrix.det_fin_two, h10]
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let g : PGL(2, ZMod 7) :=
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet)
  have hg1 : g ≠ 1 := by
    intro h1
    have h0 := congrArg (fun k : PGL(2, ZMod 7) ↦ k • ((0 : ZMod 7) : OnePoint (ZMod 7))) h1
    simp only [one_smul, g, OnePoint.pglMk_smul] at h0
    have hsmul : Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet •
        ((0 : ZMod 7) : OnePoint (ZMod 7)) = ((1 : ZMod 7) : OnePoint (ZMod 7)) := by
      rw [OnePoint.smul_some_eq_ite]
      simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    rw [hsmul] at h0
    exact h10 (OnePoint.coe_eq_coe.mp h0)
  let scheme : CrossRatioScheme (ZMod 7) (ZMod 7) (ZMod 7) :=
    { hashInv := fun _ _ ↦ I
      maskMap := fun _ _ ↦ g
      hashCheck := fun S z _ ↦ S + z }
  let z₄ : ZMod 7 := recoverZ4 (0 : ZMod 7) 1 2 (I : ZMod 7)
  refine ⟨h7, scheme, 1, 2, 0, 1, 2, z₄, h31, hg1, h01, h02, h12,
    recoverZ4_ne_z1 h01 h02 hden,
    recoverZ4_ne_z2 h01 h12 h30 hden,
    recoverZ4_ne_z3 h02 h12 h31 hden,
    affineCR_recoverZ4 h01 h02 h12 hden, rfl⟩

/-- Concrete witness for the Section 6 cross-ratio puzzle over `ZMod 7`: with `z₁ = 0`, `z₂ = 1`,
`I = 3`, `z₃ = 2`, the recovered `z₄ = 5` gives `2 ^ 5 = 32 ≡ 4 (mod 7)`, yielding an explicit
solution for `k = 4`. -/
theorem crossRatioPuzzle_witness_zmod7 :
    ∃ (_ : Fact (Nat.Prime 7)) (I : (ZMod 7)ˣ),
      (I : ZMod 7) = 3 ∧ CrossRatioPuzzleSolution 7 0 1 I 4 2 5 := by
  have h01 : (0 : ZMod 7) ≠ 1 := by decide
  have h02 : (0 : ZMod 7) ≠ 2 := by decide
  have h12 : (1 : ZMod 7) ≠ 2 := by decide
  have h50 : (5 : ZMod 7) ≠ 0 := by decide
  have hpow : (2 : ZMod 7) ^ (5 : ZMod 7).val = 4 := by decide
  have hden : ((0 : ZMod 7) - 5) * (1 - 2) ≠ 0 := by decide
  have hmul : ((0 : ZMod 7) - 2) * (1 - 5) = 3 * (((0 : ZMod 7) - 5) * (1 - 2)) := by decide
  let I : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨h7, I, rfl, h01, h02, h12, h50, ?_, hpow⟩
  change ((0 - 2 : ZMod 7) * (1 - 5)) / ((0 - 5) * (1 - 2)) = 3
  exact (div_eq_iff hden).mpr hmul

end CrossRatioPuzzle

end Papers.arxiv_2505_08115
