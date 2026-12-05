module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "Secured
   Encryption scheme based on the Ree groups", arXiv:2504.17919,
   https://arxiv.org/abs/2504.17919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2504_17919.GeneralScheme
public import Papers.arxiv_2504_17919.LogarithmicSignature
public import Papers.arxiv_2504_17919.ProposedScheme
public import Papers.arxiv_2504_17919.ReeGroup

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

/-!
# Security Analysis of the Proposed 3-Component Ree-Group Encryption Scheme

This module formalizes the brute-force, ciphertext-ambiguity, key-coupling, and blinding-space
analysis in `paper.md` (arXiv:2504.17919, Section "SECURITY
ANALYSIS" and "CONCLUSION", lines 243–277), together with sharpness counterexamples and algebraic
meet-in-the-middle factorizations.

## Main results

- `card_keySpace_eq_cube` and `card_messageSpace_eq_cube`: both the key space `A₁ × A₂ × A₃` and
  the message space `Q(q)` have cardinality `q^3` (`paper.md:247, 258, 268, 276`).
- `z1_ciphertext_only_unique_message` and `z1_uniform_of_uniform_message`: given only `z₁`, every
  candidate key `a` admits a unique consistent message `x ∈ Q(q)`, and uniform `x` induces a
  key-independent uniform `z₁` (`paper.md:247`).
- `z1_known_plaintext_v_eq`, `z1_known_plaintext_v_nonseparable`, and
  `z1_component_sensitivity`: known-plaintext coupling across all three coordinates of `ψ(a)`
  (`paper.md:247`).
- `z2_v_nonseparable`, `z2_eq_iff_zeta1_eq`, `z3_v_nonseparable`, `z3_eq_iff_v1_eq`, and
  `z2_z3_sensitive_to_any_component`: coordinate coupling and sensitivity of `z₂`, `z₃`, and
  `(z₂, z₃)` (`paper.md:249–268`).
- `z3_not_injective_for_arbitrary_cover` and `z2_not_injective_for_arbitrary_cover`: sharpness
  counterexamples over `GaloisField 3 3` showing single-component sensitivity does not hold for
  `z₂` alone or `z₃` alone without extra non-collision conditions on `v_{(t)}` (whereas `(z₂, z₃)`
  jointly is unconditionally injective).
- `z3_mitm_factorization` and `z2_mitm_factorization`: algebraic factorizations splitting `a₁`
  (`q` choices) from `(a₂, a₃)` (`q^2` choices) in `z₃` and `z₂`.
- `blinding_search_space_comparison`: cardinalities of `Z(Q(q))` (`q`), `Q(q)` (`q^3`),
  `Q(q) \ Z(Q(q))` (`q^3 - q`), and the nonzero-coordinate blinding set (`(q - 1)^3`)
  (`paper.md:270`).
-/

public section

namespace Papers.arxiv_2504_17919

/-- The message space `Q(q)` has cardinality `|F|^3` (`paper.md:247, 276`). -/
theorem card_messageSpace_eq_cube {F : Type*} [Fintype F] {n : ℕ} :
    Fintype.card (ReeSylow F n) = Fintype.card F ^ 3 :=
  ReeSylow.card_eq_cube

section CardinalitiesAndZ1

variable {F : Type*} [CommRing F] [CharP F 3]
  {n h₁ : ℕ} {μ₁ : Fin h₁ → ℕ} {h₂ : ℕ} {μ₂ : Fin h₂ → ℕ} {h₃ : ℕ} {μ₃ : Fin h₃ → ℕ}

/-- The ephemeral key space `A₁ × A₂ × A₃` has cardinality `|F|^3` (`paper.md:247, 258, 268, 276`).
-/
theorem card_keySpace_eq_cube [Fintype F]
    (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    Fintype.card (ReeKeySpace μ₁ μ₂ μ₃) = Fintype.card F ^ 3 := by
  rw [Fintype.card_prod, Fintype.card_prod,
    kp.w₁.card_coverIndex_eq_card, kp.w₂.card_coverIndex_eq_card, kp.w₃.card_coverIndex_eq_card]
  ring

/-- Ciphertext-only ambiguity of `z₁` (`paper.md:247`): for any observed `z₁ ∈ Q(q)` and ANY
candidate ephemeral key `a ∈ A₁ × A₂ × A₃`, there is a unique message `x ∈ Q(q)` matching `z₁`. -/
theorem z1_ciphertext_only_unique_message
    (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (z₁ : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    ∃! x : ReeSylow F n, (proposedEncrypt pk x a).z₁ = z₁ := by
  refine ⟨(proposedVProd pk (pk.ψ a))⁻¹ * z₁, ?_, ?_⟩
  · dsimp only
    rw [proposedEncrypt_z₁]
    group
  · intro y hy
    rw [proposedEncrypt_z₁] at hy
    rw [← hy]
    group

/-- Under a uniform message distribution on `Q(q)`, the distribution of the first ciphertext
component `z₁` is uniform on `Q(q)` and completely independent of the ephemeral key `a`
(`paper.md:247`). -/
theorem z1_uniform_of_uniform_message [Fintype F]
    (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    (Cslib.Probability.PMF.uniformOfFintype (ReeSylow F n)).map
        (fun x ↦ (proposedEncrypt pk x a).z₁) =
      Cslib.Probability.PMF.uniformOfFintype (ReeSylow F n) := by
  have hfun : (fun x : ReeSylow F n ↦ (proposedEncrypt pk x a).z₁) =
      Equiv.mulLeft (proposedVProd pk (pk.ψ a)) := by
    funext x
    exact proposedEncrypt_z₁ pk x a
  rw [hfun]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulLeft (proposedVProd pk (pk.ψ a)))

/-- Known-plaintext first-coordinate equation for `z₁` (`paper.md:247`):
`(z₁ * x⁻¹).v = coverSumV v₁ a₁' + coverSumV v₂ a₂' + coverSumV v₃ a₃'` where `a' = ψ(a)`. -/
theorem z1_known_plaintext_v_eq (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    ((proposedEncrypt pk x a).z₁ * x⁻¹).v =
      coverSumV pk.v₁ (pk.ψ a).1 + coverSumV pk.v₂ (pk.ψ a).2.1 +
        coverSumV pk.v₃ (pk.ψ a).2.2 := by
  have hcancel : (proposedEncrypt pk x a).z₁ * x⁻¹ = proposedVProd pk (pk.ψ a) := by
    rw [proposedEncrypt_z₁]
    group
  rw [hcancel, proposedVProd_eq]
  simp only [ReeSylow.mul_v, evalProd_v_eq_coverSumV]

/-- Non-separability of known-plaintext `z₁` (`paper.md:247`): if `coverSumV v₁` is surjective
onto `F`, then for every pair `(a₂', a₃')` and every target `c ∈ F`, there exists `a₁'` such that
`(v'(a₁', a₂', a₃')).v = c`. Thus checking the first coordinate cannot filter `(a₂', a₃')`
independently of `a₁'`. -/
theorem z1_known_plaintext_v_nonseparable (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (hsurj : Function.Surjective (coverSumV pk.v₁))
    (a₂' : CoverIndex μ₂) (a₃' : CoverIndex μ₃) (c : F) :
    ∃ a₁' : CoverIndex μ₁, (proposedVProd pk (a₁', a₂', a₃')).v = c := by
  obtain ⟨a₁', ha₁'⟩ := hsurj (c - coverSumV pk.v₂ a₂' - coverSumV pk.v₃ a₃')
  refine ⟨a₁', ?_⟩
  rw [proposedVProd_eq]
  simp only [ReeSylow.mul_v, evalProd_v_eq_coverSumV, ha₁']
  ring

/-- Single-component sensitivity of `z₁` for fixed plaintext `x` (`paper.md:247`): changing any
single component of `a' = (a₁', a₂', a₃')` preserves `v'(a') * x` if and only if the corresponding
cover evaluation `vₜ'(aₜ')` is unchanged. -/
theorem z1_component_sensitivity (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a₁ b₁ : CoverIndex μ₁) (a₂ b₂ : CoverIndex μ₂) (a₃ b₃ : CoverIndex μ₃) :
    (proposedVProd pk (a₁, a₂, a₃) * x = proposedVProd pk (b₁, a₂, a₃) * x ↔
      pk.v₁.evalProd a₁ = pk.v₁.evalProd b₁) ∧
    (proposedVProd pk (a₁, a₂, a₃) * x = proposedVProd pk (a₁, b₂, a₃) * x ↔
      pk.v₂.evalProd a₂ = pk.v₂.evalProd b₂) ∧
    (proposedVProd pk (a₁, a₂, a₃) * x = proposedVProd pk (a₁, a₂, b₃) * x ↔
      pk.v₃.evalProd a₃ = pk.v₃.evalProd b₃) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [proposedVProd_eq]
  · simp [proposedVProd_eq]
  · simp [proposedVProd_eq]

end CardinalitiesAndZ1

section Z2AndZ3Analysis

variable {F : Type*} [CommRing F] [CharP F 3]
  {n h₁ : ℕ} {μ₁ : Fin h₁ → ℕ} {h₂ : ℕ} {μ₂ : Fin h₂ → ℕ} {h₃ : ℕ} {μ₃ : Fin h₃ → ℕ}

/-- Non-separability of `z₂.v` (`paper.md:253–258`): if `coverSumV v₂` is surjective onto `F`,
then for every `(a₁, a₃)` and every target `c ∈ F`, there exists `a₂` with `z₂(a₁, a₂, a₃).v = c`
(and symmetrically for `a₃` when `coverSumV v₃` is surjective). -/
theorem z2_v_nonseparable (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (x : ReeSylow F n) :
    (Function.Surjective (coverSumV kp.v₂) →
      ∀ (a₁ : CoverIndex μ₁) (a₃ : CoverIndex μ₃) (c : F),
        ∃ a₂ : CoverIndex μ₂, (proposedEncrypt kp.toPublicKey x (a₁, a₂, a₃)).z₂.v = c) ∧
    (Function.Surjective (coverSumV kp.v₃) →
      ∀ (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) (c : F),
        ∃ a₃ : CoverIndex μ₃, (proposedEncrypt kp.toPublicKey x (a₁, a₂, a₃)).z₂.v = c) := by
  constructor
  · intro hsurj a₁ a₃ c
    obtain ⟨a₂, ha₂⟩ := hsurj (c + (kp.ρ₁ 0).v - coverSumV kp.v₁ a₁ - coverSumV kp.v₃ a₃ -
      kp.w₁.evalSum a₁ - (kp.ρ₃ (Fin.last h₃)).v)
    refine ⟨a₂, ?_⟩
    rw [proposed_z2_v_eq, ha₂]
    ring
  · intro hsurj a₁ a₂ c
    obtain ⟨a₃, ha₃⟩ := hsurj (c + (kp.ρ₁ 0).v - coverSumV kp.v₁ a₁ - coverSumV kp.v₂ a₂ -
      kp.w₁.evalSum a₁ - (kp.ρ₃ (Fin.last h₃)).v)
    refine ⟨a₃, ?_⟩
    rw [proposed_z2_v_eq, ha₃]
    ring

/-- Single-component sensitivity of `z₂` in the first key component (`paper.md:258`): holding
`(a₂, a₃)` fixed, `z₂(a₁, a₂, a₃) = z₂(b₁, a₂, a₃) ↔ ζ₁'(a₁) = ζ₁'(b₁)`. -/
theorem z2_eq_iff_zeta1_eq (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a₁ b₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) (a₃ : CoverIndex μ₃) :
    (proposedEncrypt pk x (a₁, a₂, a₃)).z₂ = (proposedEncrypt pk x (b₁, a₂, a₃)).z₂ ↔
      pk.ζ₁.evalProd a₁ = pk.ζ₁.evalProd b₁ := by
  simp [proposedEncrypt_z₂, proposedZeta_eq]

/-- Non-separability of `z₃.v` (`paper.md:263–268`): if `coverSumV vₜ` is surjective onto `F`,
then every choice of the remaining two components admits a completion matching any target `c ∈ F`
for `z₃.v`. -/
theorem z3_v_nonseparable (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (x : ReeSylow F n) :
    (Function.Surjective (coverSumV pk.v₁) →
      ∀ (a₂ : CoverIndex μ₂) (a₃ : CoverIndex μ₃) (c : F),
        ∃ a₁ : CoverIndex μ₁, (proposedEncrypt pk x (a₁, a₂, a₃)).z₃.v = c) ∧
    (Function.Surjective (coverSumV pk.v₂) →
      ∀ (a₁ : CoverIndex μ₁) (a₃ : CoverIndex μ₃) (c : F),
        ∃ a₂ : CoverIndex μ₂, (proposedEncrypt pk x (a₁, a₂, a₃)).z₃.v = c) ∧
    (Function.Surjective (coverSumV pk.v₃) →
      ∀ (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) (c : F),
        ∃ a₃ : CoverIndex μ₃, (proposedEncrypt pk x (a₁, a₂, a₃)).z₃.v = c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsurj a₂ a₃ c
    obtain ⟨a₁, ha₁⟩ := hsurj (c - coverSumV pk.v₂ a₂ - coverSumV pk.v₃ a₃)
    exact ⟨a₁, by rw [proposed_z3_v_eq, ha₁]; ring⟩
  · intro hsurj a₁ a₃ c
    obtain ⟨a₂, ha₂⟩ := hsurj (c - coverSumV pk.v₁ a₁ - coverSumV pk.v₃ a₃)
    exact ⟨a₂, by rw [proposed_z3_v_eq, ha₂]; ring⟩
  · intro hsurj a₁ a₂ c
    obtain ⟨a₃, ha₃⟩ := hsurj (c - coverSumV pk.v₁ a₁ - coverSumV pk.v₂ a₂)
    exact ⟨a₃, by rw [proposed_z3_v_eq, ha₃]; ring⟩

/-- Single-component sensitivity of `z₃` in the first key component (`paper.md:268`): holding
`(a₂, a₃)` fixed, `z₃(a₁, a₂, a₃) = z₃(b₁, a₂, a₃) ↔ v₁'(a₁) = v₁'(b₁)`. -/
theorem z3_eq_iff_v1_eq (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a₁ b₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) (a₃ : CoverIndex μ₃) :
    (proposedEncrypt pk x (a₁, a₂, a₃)).z₃ = (proposedEncrypt pk x (b₁, a₂, a₃)).z₃ ↔
      pk.v₁.evalProd a₁ = pk.v₁.evalProd b₁ := by
  simp [proposedEncrypt_z₃, proposedLambda_eq]

/-- Unconditional joint sensitivity of `(z₂, z₃)` (`paper.md:258, 268`): for EVERY valid key pair,
changing any of `a₁, a₂, a₃` strictly changes the pair `(z₂, z₃)`. -/
theorem z2_z3_sensitive_to_any_component (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) {a b : ReeKeySpace μ₁ μ₂ μ₃} (hab : a ≠ b) :
    ((proposedEncrypt kp.toPublicKey x a).z₂, (proposedEncrypt kp.toPublicKey x a).z₃) ≠
      ((proposedEncrypt kp.toPublicKey x b).z₂, (proposedEncrypt kp.toPublicKey x b).z₃) :=
  fun h ↦ hab (proposed_z2_z3_injective kp x h)

/-- Algebraic meet-in-the-middle factorization of `z₃`: `(v₁'(a₁))⁻¹ * z₃` depends only on
`(a₂, a₃)` (splitting the `q^3` key space into `q` candidates for `a₁` versus `q^2` candidates for
`(a₂, a₃)`). -/
theorem z3_mitm_factorization (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    (pk.v₁.evalProd a.1)⁻¹ * (proposedEncrypt pk x a).z₃ =
      projWSProd pk.v₂ a.2.1 * projWSProd pk.v₃ a.2.2 *
        projVProd pk.v₃ a.2.2 * projVProd pk.v₂ a.2.1 := by
  rw [proposedEncrypt_z₃, proposedLambda_eq]
  group

/-- Algebraic meet-in-the-middle factorization of `z₂`: `(ζ₁'(a₁))⁻¹ * z₂` depends only on
`(a₂, a₃)` (likewise splitting `a₁` of size `q` from `(a₂, a₃)` of size `q^2`). -/
theorem z2_mitm_factorization (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    (pk.ζ₁.evalProd a.1)⁻¹ * (proposedEncrypt pk x a).z₂ =
      pk.ζ₂.evalProd a.2.1 * pk.ζ₃.evalProd a.2.2 *
        projWProd pk.v₃ a.2.2 * projVProd pk.v₃ a.2.2 * projVProd pk.v₂ a.2.1 := by
  rw [proposedEncrypt_z₂, proposedZeta_eq]
  group

/-- Blinding-element search-space comparison (`paper.md:270`): comparing the center `Z(Q(q))`
(`q`), the full group `Q(q)` (`q^3`), the non-central set `Q(q) \ Z(Q(q))` (`q^3 - q`), and the
standing nonzero-coordinate blinding set (`(q - 1)^3`, `paper.md:130`). -/
theorem blinding_search_space_comparison [Fintype F] [DecidableEq F] :
    Fintype.card (Subgroup.center (ReeSylow F n)) = Fintype.card F ∧
    Fintype.card (ReeSylow F n) = Fintype.card F ^ 3 ∧
    Fintype.card { ρ : ReeSylow F n // ρ ∉ Subgroup.center (ReeSylow F n) } =
      Fintype.card F ^ 3 - Fintype.card F ∧
    Fintype.card { ρ : ReeSylow F n // ρ.v ≠ 0 ∧ ρ.w ≠ 0 ∧ ρ.σ ≠ 0 } =
      (Fintype.card F - 1) ^ 3 := by
  refine ⟨ReeSylow.card_center, ReeSylow.card_eq_cube, ReeSylow.card_compl_center, ?_⟩
  let e : { ρ : ReeSylow F n // ρ.v ≠ 0 ∧ ρ.w ≠ 0 ∧ ρ.σ ≠ 0 } ≃
      { x : F // x ≠ 0 } × { x : F // x ≠ 0 } × { x : F // x ≠ 0 } :=
    { toFun := fun ρ ↦ (⟨ρ.1.v, ρ.2.1⟩, ⟨ρ.1.w, ρ.2.2.1⟩, ⟨ρ.1.σ, ρ.2.2.2⟩)
      invFun := fun t ↦ ⟨⟨t.1.1, t.2.1.1, t.2.2.1⟩, ⟨t.1.2, t.2.1.2, t.2.2.2⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hnz : Fintype.card { x : F // x ≠ 0 } = Fintype.card F - 1 := by
    have h0 : Fintype.card { x : F // x = 0 } = 1 := Fintype.card_unique
    simpa only [h0] using Fintype.card_subtype_compl (fun x : F ↦ x = 0)
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, hnz]
  ring

end Z2AndZ3Analysis

section SharpnessCounterexamples

local instance instFactPrimeThreeSec : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Sharpness counterexample for `paper.md:268`: without an additional injectivity assumption on
the random covers `v_{(t)}`, changing `a₁` does NOT necessarily change `z₃` alone, even on an
`IsValid` key pair over `F_27 = GaloisField 3 3` (whereas `(z₂, z₃)` strictly changes). -/
theorem z3_not_injective_for_arbitrary_cover :
    ∃ (kp : ProposedKeyPair (GaloisField 3 3) 1 3 (fun _ ↦ 3) 3 (fun _ ↦ 3) 3 (fun _ ↦ 3))
      (x : ReeSylow (GaloisField 3 3) 1)
      (a b : ReeKeySpace (fun _ : Fin 3 ↦ 3) (fun _ : Fin 3 ↦ 3) (fun _ : Fin 3 ↦ 3)),
      kp.IsValid ∧ a ≠ b ∧
      (proposedEncrypt kp.toPublicKey x a).z₃ = (proposedEncrypt kp.toPublicKey x b).z₃ := by
  let e1 : ReeSylow (GaloisField 3 3) 1 := ⟨1, 1, 1⟩
  let kp : ProposedKeyPair (GaloisField 3 3) 1 3 (fun _ ↦ 3) 3 (fun _ ↦ 3) 3 (fun _ ↦ 3) :=
    { w₁ := galoisFieldTameLogSignature 1
      w₂ := galoisFieldTameLogSignature 1
      w₃ := galoisFieldTameLogSignature 1
      v₁ := ⟨fun _ _ ↦ e1⟩
      v₂ := ⟨fun _ _ ↦ e1⟩
      v₃ := ⟨fun _ _ ↦ e1⟩
      ρ₁ := fun _ ↦ e1
      ρ₂ := fun _ ↦ e1
      ρ₃ := fun _ ↦ e1
      ψ := id
      hlink₁₂ := rfl
      hlink₂₃ := rfl }
  have he1 : e1 ∉ Subgroup.center (ReeSylow (GaloisField 3 3) 1) := by
    rw [ReeSylow.mem_center_iff]; exact fun h ↦ one_ne_zero h.1
  have hvalid : kp.IsValid := by
    rw [ProposedKeyPair.isValid_iff]
    exact ⟨fun _ _ ↦ ⟨one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ _ ↦ ⟨one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ _ ↦ ⟨one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ ↦ ⟨he1, one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ ↦ ⟨he1, one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ ↦ ⟨he1, one_ne_zero, one_ne_zero, one_ne_zero⟩⟩
  let a₁ : CoverIndex (fun _ : Fin 3 ↦ 3) := fun _ ↦ (0 : Fin 3)
  let b₁ : CoverIndex (fun _ : Fin 3 ↦ 3) := fun _ ↦ (1 : Fin 3)
  refine ⟨kp, 1, (a₁, a₁, a₁), (b₁, a₁, a₁), hvalid, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun t ↦ t.1 0) h
    exact (by decide : (0 : Fin 3) ≠ 1) h0
  · rw [z3_eq_iff_v1_eq, ProposedKeyPair.toPublicKey_v₁,
      GroupCover.evalProd_three, GroupCover.evalProd_three]

/-- Sharpness counterexample for `paper.md:258`: without an additional non-collision condition on
`v_{(1)}` relative to `w_{(1)}`, changing `a₁` can leave `z₂` alone unchanged even on an `IsValid`
key pair over `F_27 = GaloisField 3 3` (whereas `(z₂, z₃)` strictly changes). -/
theorem z2_not_injective_for_arbitrary_cover :
    ∃ (kp : ProposedKeyPair (GaloisField 3 3) 1 3 (fun _ ↦ 3) 3 (fun _ ↦ 3) 3 (fun _ ↦ 3))
      (x : ReeSylow (GaloisField 3 3) 1)
      (a b : ReeKeySpace (fun _ : Fin 3 ↦ 3) (fun _ : Fin 3 ↦ 3) (fun _ : Fin 3 ↦ 3)),
      kp.IsValid ∧ a ≠ b ∧
      (proposedEncrypt kp.toPublicKey x a).z₂ = (proposedEncrypt kp.toPublicKey x b).z₂ := by
  let w := galoisFieldTameLogSignature 1
  let s₀ : GaloisField 3 3 := w.blocks 0 0
  let s₁ : GaloisField 3 3 := w.blocks 0 1
  have hs₀ : s₀ = 0 := galoisFieldTameLogSignature_blocks_zero 1 0
  have hs₁ : s₁ ≠ 0 := by
    intro h
    have h01 : w.evalSum (fun _ ↦ (0 : Fin 3)) =
        w.evalSum (fun i ↦ if i = 0 then (1 : Fin 3) else 0) := by
      rw [TameLogSignature.evalSum_eq_sum, TameLogSignature.evalSum_eq_sum,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [ite_true, (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0), ite_false]
      change s₀ + w.blocks 1 0 + w.blocks 2 0 = s₁ + w.blocks 1 0 + w.blocks 2 0
      rw [hs₀, h]
    have heq := w.bijective_evalSum.1 h01
    have h0 := congrFun heq 0
    exact (by decide : (0 : Fin 3) ≠ 1) h0
  have h3 : (3 : GaloisField 3 3) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (GaloisField 3 3) 3
  have h1_ne_neg1 : (1 : GaloisField 3 3) ≠ -1 := by
    intro h
    have : (1 : GaloisField 3 3) = 0 := by linear_combination h3 - h
    exact one_ne_zero this
  have hneg1 : (-1 : GaloisField 3 3) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  obtain ⟨y, hy_ne, hy_v1⟩ : ∃ y : GaloisField 3 3,
      y ≠ 0 ∧ (⟨-s₁, y, 0⟩ * (ReeSylow.alpha (n := 1) s₁)⁻¹).w ≠ 0 := by
    by_cases h : (⟨-s₁, 1, 0⟩ * (ReeSylow.alpha (n := 1) s₁)⁻¹).w = 0
    · refine ⟨-1, hneg1, fun h' ↦ ?_⟩
      simp only [ReeSylow.mul_w, ReeSylow.inv_w, ReeSylow.inv_v, ReeSylow.alpha_v,
        ReeSylow.alpha_w] at h h'
      have : (1 : GaloisField 3 3) = -1 := by linear_combination h - h'
      exact h1_ne_neg1 this
    · exact ⟨1, one_ne_zero, h⟩
  obtain ⟨z, hz_ne, hz_v1⟩ : ∃ z : GaloisField 3 3,
      z ≠ 0 ∧ (⟨-s₁, y, z⟩ * (ReeSylow.alpha (n := 1) s₁)⁻¹).σ ≠ 0 := by
    by_cases h : (⟨-s₁, y, 1⟩ * (ReeSylow.alpha (n := 1) s₁)⁻¹).σ = 0
    · refine ⟨-1, hneg1, fun h' ↦ ?_⟩
      simp only [ReeSylow.mul_σ, ReeSylow.inv_σ, ReeSylow.inv_v,
        ReeSylow.alpha_v, ReeSylow.alpha_w, ReeSylow.alpha_σ] at h h'
      have : (1 : GaloisField 3 3) = -1 := by linear_combination h - h'
      exact h1_ne_neg1 this
    · exact ⟨1, one_ne_zero, h⟩
  let u0 : ReeSylow (GaloisField 3 3) 1 := ⟨-s₁, y, z⟩
  let u1 : ReeSylow (GaloisField 3 3) 1 := u0 * (ReeSylow.alpha s₁)⁻¹
  have hu1_v : u1.v ≠ 0 := by
    dsimp [u1, u0]
    rw [ReeSylow.mul_v, ReeSylow.inv_v, ReeSylow.alpha_v]
    intro h
    have : s₁ = 0 := by linear_combination h + s₁ * h3
    exact hs₁ this
  have hu1_w : u1.w ≠ 0 := by
    simpa [u1, u0, ReeSylow.mul_w] using hy_v1
  have hu1_σ : u1.σ ≠ 0 := hz_v1
  let e1 : ReeSylow (GaloisField 3 3) 1 := ⟨1, 1, 1⟩
  let kp : ProposedKeyPair (GaloisField 3 3) 1 3 (fun _ ↦ 3) 3 (fun _ ↦ 3) 3 (fun _ ↦ 3) :=
    { w₁ := w
      w₂ := w
      w₃ := w
      v₁ := ⟨fun i j ↦ if i = 0 ∧ j = 0 then u0 else if i = 0 ∧ j = 1 then u1 else e1⟩
      v₂ := ⟨fun _ _ ↦ e1⟩
      v₃ := ⟨fun _ _ ↦ e1⟩
      ρ₁ := fun _ ↦ e1
      ρ₂ := fun _ ↦ e1
      ρ₃ := fun _ ↦ e1
      ψ := id
      hlink₁₂ := rfl
      hlink₂₃ := rfl }
  have he1 : e1 ∉ Subgroup.center (ReeSylow (GaloisField 3 3) 1) := by
    rw [ReeSylow.mem_center_iff]; exact fun h ↦ one_ne_zero h.1
  have hvalid : kp.IsValid := by
    rw [ProposedKeyPair.isValid_iff]
    refine ⟨fun i j ↦ ?_,
      fun _ _ ↦ ⟨one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ _ ↦ ⟨one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ ↦ ⟨he1, one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ ↦ ⟨he1, one_ne_zero, one_ne_zero, one_ne_zero⟩,
      fun _ ↦ ⟨he1, one_ne_zero, one_ne_zero, one_ne_zero⟩⟩
    dsimp only [kp]
    split_ifs
    · exact ⟨neg_ne_zero.mpr hs₁, hy_ne, hz_ne⟩
    · exact ⟨hu1_v, hu1_w, hu1_σ⟩
    · exact ⟨one_ne_zero, one_ne_zero, one_ne_zero⟩
  let a₁ : CoverIndex (fun _ : Fin 3 ↦ 3) := fun _ ↦ (0 : Fin 3)
  let b₁ : CoverIndex (fun _ : Fin 3 ↦ 3) := fun i ↦ if i = 0 then (1 : Fin 3) else (0 : Fin 3)
  refine ⟨kp, 1, (a₁, a₁, a₁), (b₁, a₁, a₁), hvalid, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun t ↦ t.1 0) h
    exact (by decide : (0 : Fin 3) ≠ 1) h0
  · rw [z2_eq_iff_zeta1_eq, ProposedKeyPair.toPublicKey_ζ₁,
      kp.evalProd_zeta₁ a₁, kp.evalProd_zeta₁ b₁]
    congr 2
    rw [GroupCover.evalProd_three, GroupCover.evalProd_three]
    have hblock0 : kp.factor₁.blocks 0 (a₁ 0) = kp.factor₁.blocks 0 (b₁ 0) := by
      rw [ProposedKeyPair.factor₁_blocks, ProposedKeyPair.factor₁_blocks]
      dsimp only [kp, a₁, b₁]
      simp only [ite_true, and_self, (by decide : (1 : Fin 3) ≠ 0), and_false, ite_false]
      change u0 * ReeSylow.alpha s₀ = u1 * ReeSylow.alpha s₁
      have hα0 : ReeSylow.alpha (n := 1) s₀ = 1 := by rw [hs₀]; ext <;> simp
      rw [hα0, mul_one]
      simp [u1]
    have hblock1 : kp.factor₁.blocks 1 (a₁ 1) = kp.factor₁.blocks 1 (b₁ 1) := by
      simp [a₁, b₁]
    have hblock2 : kp.factor₁.blocks 2 (a₁ 2) = kp.factor₁.blocks 2 (b₁ 2) := by
      simp [a₁, b₁]
    rw [hblock0, hblock1, hblock2]

end SharpnessCounterexamples

end Papers.arxiv_2504_17919
