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

public import Cslib.Crypto.Negligible
public import Cslib.Crypto.Protocols.Commitment.Defs
public import Cslib.Crypto.Protocols.Commitment.Scheme
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2505_08115.CrossRatioScheme
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.Compactification.OnePoint.Stabilizer

/-!
# Invariant Indistinguishability under Projective Masking

This module formalizes the main theorem of Stanislav Semenov, *Invariant-Based Cryptography:
Toward a General Framework* (`arXiv:2505.08115`), **Theorem (Invariant Indistinguishability under
Projective Masking)** (`main.tex:369-398`), together with the finite-output conditioned variant,
Bayesian posterior independence, exact recovery probability bounds, asymptotic negligibility,
sharpness of hiding the fourth point `z₄`, and the Section 5.2 perfectly hiding commitment
instantiation (`main.tex:480-491`).

## Main definitions

* `Papers.arxiv_2505_08115.pglMaskEquiv`: sharp 3-transitivity bijection
  `PGL(2, K) ≃ (Fin 3 ↪ OnePoint K)` sending `g ↦ g • t`.
* `Papers.arxiv_2505_08115.uniformPGL` and `Papers.arxiv_2505_08115.uniformPGLVec`:
  uniform distribution on `PGL(2, K)` and `N` independent uniform draws on `Fin N → PGL(2, K)`.
* `Papers.arxiv_2505_08115.ValidCrossRatioSession`: a session quadruple `(z₁, z₂, z₃, z₄)` on
  `OnePoint K` with pairwise distinct `(z₁, z₂, z₃)` and cross-ratio equal to `I ∈ Kˣ`.
* `Papers.arxiv_2505_08115.maskedSessionTranscript`: the distribution of `N` independently
  `PGL(2, K)`-masked triples `((f_i • z₁⁽ⁱ⁾, f_i • z₂⁽ⁱ⁾, f_i • z₃⁽ⁱ⁾))_{i=1}^N`.
* `Papers.arxiv_2505_08115.invariantRecoveryGame`: the invariant recovery security game for an
  arbitrary (possibly randomized, unbounded) adversary observing `N` masked triples.
* `Papers.arxiv_2505_08115.crossRatioCommitment`: the Section 5.2 commitment scheme using
  projective masking, packaged in `Cslib.Crypto.Protocols.Commitment.Scheme`.

## Main results

* `Papers.arxiv_2505_08115.singleSession_maskedTriple_eq_uniform` and
  `Papers.arxiv_2505_08115.maskedSessionTranscript_eq_uniform`: masking any sequence of `N`
  distinct triples by independent uniform `f_i ∈ PGL(2, K)` produces the exact uniform
  distribution on `Fin N → (Fin 3 ↪ OnePoint K)`, completely independent of the invariant `I`.
* `Papers.arxiv_2505_08115.finiteMaskedTriple_eq_uniform`: conditioning `f ∈ PGL(2, K)` on
  keeping all three masked points finite in `K` likewise produces the exact uniform distribution on
  `Fin 3 ↪ K`, independent of `I`.
* `Papers.arxiv_2505_08115.invariant_indistinguishability_statisticallyClose`,
  `Papers.arxiv_2505_08115.invariant_indistinguishability_advantage_zero`, and
  `Papers.arxiv_2505_08115.invariant_indistinguishability_asymptotic`: exact zero statistical
  distance, zero distinguishing advantage for arbitrary adversaries, and asymptotic
  `Cslib.Crypto.Game.Indistinguishable` security for any unbounded session count `N`
  (`main.tex:369-398`).
* `Papers.arxiv_2505_08115.invariant_posterior_eq_prior`: Bayesian posterior independence of `I`
  given any observed masked transcript.
* `Papers.arxiv_2505_08115.invariant_recovery_prob_zmod` and
  `Papers.arxiv_2505_08115.invariant_recovery_negligible`: exact recovery success probability
  `1 / (M - 1)` for a uniformly random invariant `I ∈ (ZMod M)ˣ`, and `Cslib.Crypto.Negligible`
  decay for super-polynomially growing prime moduli `M(n) > 2 ^ n` (`main.tex:369-381`).
* `Papers.arxiv_2505_08115.fourthPoint_reveals_invariant`: sharpness showing that revealing
  `f • z₄` deterministically recovers `I` (`main.tex:380, 393-395`).
* `Papers.arxiv_2505_08115.crossRatioCommitment_perfectlyHiding` and
  `Papers.arxiv_2505_08115.crossRatioCommitment_not_perfectlyBinding`: Section 5.2 commitment
  analysis.
-/

public section

namespace Papers.arxiv_2505_08115

open scoped ENNReal MatrixGroups NNReal

section SharpThreeTransitivity

/-- The reference ordered triple `(∞, 0, 1)` of pairwise distinct points on `OnePoint K`,
normalized so that `projectiveCR ∞ 0 1 z = z`. -/
def inftyZeroOneTriple (K : Type*) [Field K] : Fin 3 ↪ OnePoint K :=
  ⟨![(OnePoint.infty : OnePoint K), ((0 : K) : OnePoint K), ((1 : K) : OnePoint K)], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

variable {K : Type*} [Field K]

/-- Evaluating `projectiveCR` at `(∞, 0, 1)` and any `z` returns `z`. -/
theorem projectiveCR_inftyZeroOneTriple [DecidableEq K] (z : OnePoint K) :
    projectiveCR (inftyZeroOneTriple K 0) (inftyZeroOneTriple K 1)
      (inftyZeroOneTriple K 2) z = z :=
  projectiveCR_infty_zero_one z

/-- **Sharp 3-transitivity bijection of `PGL(2, K)` on `OnePoint K`**: for any ordered triple `t`
of pairwise distinct points on `OnePoint K`, the orbit map `g ↦ g • t` is a bijection from
`PGL(2, K)` onto all ordered triples of pairwise distinct points `Fin 3 ↪ OnePoint K`. -/
noncomputable def pglMaskEquiv [DecidableEq K] (t : Fin 3 ↪ OnePoint K) :
    PGL(2, K) ≃ (Fin 3 ↪ OnePoint K) :=
  Equiv.ofBijective (fun g : PGL(2, K) ↦ g • t) <| by
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ h
      have hfix : g₂⁻¹ * g₁ ∈
          fixingSubgroup PGL(2, K) ({t 0, t 1, t 2} : Set (OnePoint K)) := by
        rw [mem_fixingSubgroup_iff]
        intro x hx
        rcases hx with rfl | rfl | rfl
        · have h0 := congrArg (fun e : Fin 3 ↪ OnePoint K ↦ e 0) h
          change g₁ • t 0 = g₂ • t 0 at h0
          rw [mul_smul, h0, inv_smul_smul]
        · have h1 := congrArg (fun e : Fin 3 ↪ OnePoint K ↦ e 1) h
          change g₁ • t 1 = g₂ • t 1 at h1
          rw [mul_smul, h1, inv_smul_smul]
        · have h2 := congrArg (fun e : Fin 3 ↪ OnePoint K ↦ e 2) h
          change g₁ • t 2 = g₂ • t 2 at h2
          rw [mul_smul, h2, inv_smul_smul]
      rw [OnePoint.fixingSubgroup_pgl_eq_bot
        (t.injective.ne (by decide : (0 : Fin 3) ≠ 1))
        (t.injective.ne (by decide : (0 : Fin 3) ≠ 2))
        (t.injective.ne (by decide : (1 : Fin 3) ≠ 2)),
        Subgroup.mem_bot] at hfix
      exact (inv_mul_eq_one.mp hfix).symm
    · intro w
      exact MulAction.IsPretransitive.exists_smul_eq t w

/-- Evaluating `pglMaskEquiv t` at `g` gives `g • t`. -/
@[simp]
theorem pglMaskEquiv_apply [DecidableEq K] (t : Fin 3 ↪ OnePoint K) (g : PGL(2, K)) :
    pglMaskEquiv t g = g • t := by
  unfold pglMaskEquiv
  rfl

/-- Over a finite field `K`, the cardinality of `Fin 3 ↪ OnePoint K` equals `|PGL(2, K)| =
|K|³ - |K|`. -/
theorem card_distinctTriple_eq_natCard_PGL [Fintype K] [Fintype (Fin 3 ↪ OnePoint K)] :
    Fintype.card (Fin 3 ↪ OnePoint K) = Fintype.card K ^ 3 - Fintype.card K := by
  classical
  have h1 : Nat.card PGL(2, K) = Nat.card (Fin 3 ↪ OnePoint K) :=
    Nat.card_congr (pglMaskEquiv (inftyZeroOneTriple K))
  rw [TauCeti.natCard_PGL_fin_two K, Nat.card_eq_fintype_card] at h1
  exact h1.symm

end SharpThreeTransitivity

/-! ### Uniform sampling on `PGL(2, K)` and exact masking distributions -/

section UniformMasking

/-- Uniform probability mass function on `PGL(2, K)` over a finite field `K`. -/
noncomputable def uniformPGL (K : Type*) [Field K] [Fintype K] : PMF PGL(2, K) :=
  @Cslib.Probability.PMF.uniformOfFintype PGL(2, K) (Fintype.ofFinite PGL(2, K)) ⟨1⟩

/-- Every transformation `g ∈ PGL(2, K)` has exact probability `(Nat.card PGL(2, K))⁻¹ =
(|K|³ - |K|)⁻¹`. -/
theorem uniformPGL_apply (K : Type*) [Field K] [Fintype K] (g : PGL(2, K)) :
    uniformPGL K g = ((Fintype.card K ^ 3 - Fintype.card K : ℕ) : ℝ≥0∞)⁻¹ := by
  let instPGL : Fintype PGL(2, K) := Fintype.ofFinite PGL(2, K)
  rw [uniformPGL, @Cslib.Probability.PMF.uniformOfFintype_apply PGL(2, K) instPGL ⟨1⟩ g,
    ← @Nat.card_eq_fintype_card PGL(2, K) instPGL, TauCeti.natCard_PGL_fin_two K]

/-- Independent uniform distribution over `N` masking transformations `(f₁, ..., f_N) ∈ PGL(2, K)^N`
(`main.tex:378`). -/
noncomputable def uniformPGLVec (K : Type*) [Field K] [Fintype K] (N : ℕ) :
    PMF (Fin N → PGL(2, K)) :=
  @Cslib.Probability.PMF.uniformOfFintype (Fin N → PGL(2, K))
    (@Pi.instFintype (Fin N) (fun _ ↦ PGL(2, K)) _ _ (fun _ ↦ Fintype.ofFinite PGL(2, K)))
    ⟨fun _ ↦ 1⟩

/-- The joint probability mass of `fs : Fin N → PGL(2, K)` under `uniformPGLVec K N` factors as the
independent product `∏ i, uniformPGL K (fs i)`. -/
theorem uniformPGLVec_apply (K : Type*) [Field K] [Fintype K] (N : ℕ)
    (fs : Fin N → PGL(2, K)) :
    uniformPGLVec K N fs = ∏ i : Fin N, uniformPGL K (fs i) := by
  let instPGL : Fintype PGL(2, K) := Fintype.ofFinite PGL(2, K)
  let instVec : Fintype (Fin N → PGL(2, K)) :=
    @Pi.instFintype (Fin N) (fun _ ↦ PGL(2, K)) _ _ (fun _ ↦ instPGL)
  rw [uniformPGLVec,
    @Cslib.Probability.PMF.uniformOfFintype_apply (Fin N → PGL(2, K)) instVec ⟨fun _ ↦ 1⟩ fs]
  simp_rw [uniformPGL, @Cslib.Probability.PMF.uniformOfFintype_apply PGL(2, K) instPGL ⟨1⟩]
  rw [@Fintype.card_fun (Fin N) PGL(2, K) _ _ instPGL, Fintype.card_fin, Nat.cast_pow,
    ENNReal.inv_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Uniform distribution on ordered triples of pairwise distinct points on `OnePoint K`. -/
noncomputable def uniformDistinctTriple (K : Type*) [Field K] [Fintype K] :
    PMF (Fin 3 ↪ OnePoint K) :=
  @Cslib.Probability.PMF.uniformOfFintype (Fin 3 ↪ OnePoint K) _ ⟨inftyZeroOneTriple K⟩

/-- Uniform distribution on `N`-tuples of ordered distinct triples on `OnePoint K`. -/
noncomputable def uniformDistinctTripleVec (K : Type*) [Field K] [Fintype K]
    (N : ℕ) : PMF (Fin N → (Fin 3 ↪ OnePoint K)) :=
  @Cslib.Probability.PMF.uniformOfFintype (Fin N → (Fin 3 ↪ OnePoint K)) _
    ⟨fun _ ↦ inftyZeroOneTriple K⟩

variable {K : Type*} [Field K] [Fintype K]

/-- **Single-session exact uniformity**: applying a uniformly random `g ∈ PGL(2, K)` to ANY ordered
triple `t` of distinct points on `OnePoint K` yields `uniformDistinctTriple K`, independent of `t`.
-/
theorem singleSession_maskedTriple_eq_uniform [DecidableEq K] (t : Fin 3 ↪ OnePoint K) :
    (uniformPGL K).map (fun g ↦ g • t) = uniformDistinctTriple K := by
  let instPGL : Fintype PGL(2, K) := Fintype.ofFinite PGL(2, K)
  let instNe : Nonempty (Fin 3 ↪ OnePoint K) := ⟨inftyZeroOneTriple K⟩
  exact @Cslib.Probability.PMF.uniformOfFintype_map_equiv PGL(2, K) (Fin 3 ↪ OnePoint K)
    instPGL _ ⟨1⟩ instNe (pglMaskEquiv t)

/-- **Multi-session exact uniformity**: for ANY `N : ℕ` and ANY sequence of `N` distinct triples
`ts : Fin N → (Fin 3 ↪ OnePoint K)`, applying `N` independent uniform masking transformations
`fs : Fin N → PGL(2, K)` yields `uniformDistinctTripleVec K N`, independent of `ts`. -/
theorem multiSession_maskedTriple_eq_uniform [DecidableEq K] {N : ℕ}
    (ts : Fin N → (Fin 3 ↪ OnePoint K)) :
    (uniformPGLVec K N).map (fun fs i ↦ fs i • ts i) = uniformDistinctTripleVec K N := by
  let instPGL : Fintype PGL(2, K) := Fintype.ofFinite PGL(2, K)
  let instVec : Fintype (Fin N → PGL(2, K)) :=
    @Pi.instFintype (Fin N) (fun _ ↦ PGL(2, K)) _ _ (fun _ ↦ instPGL)
  let instNe : Nonempty (Fin N → (Fin 3 ↪ OnePoint K)) := ⟨fun _ ↦ inftyZeroOneTriple K⟩
  exact @Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (Fin N → PGL(2, K)) (Fin N → (Fin 3 ↪ OnePoint K))
    instVec _ ⟨fun _ ↦ 1⟩ instNe (Equiv.piCongrRight fun i ↦ pglMaskEquiv (ts i))

/-! ### Finite-point conditioned masking (`z̃_j ∈ K`) -/

/-- Lift an ordered triple of distinct affine points `Fin 3 ↪ K` to `Fin 3 ↪ OnePoint K`. -/
def affineToProjectiveTriple (w : Fin 3 ↪ K) : Fin 3 ↪ OnePoint K :=
  w.trans ⟨((↑) : K → OnePoint K), OnePoint.coe_injective⟩

/-- Extract the finite coordinate of `x : OnePoint K`, returning `0` at `∞`. -/
private def onePointToAffine (x : OnePoint K) : K :=
  x.elim 0 id

omit [Fintype K] in
private theorem coe_onePointToAffine {x : OnePoint K} (hx : x ≠ (OnePoint.infty : OnePoint K)) :
    ((onePointToAffine x : K) : OnePoint K) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe a => rfl

/-- The finite subset of `PGL(2, K)` transformations sending a given distinct triple `t` into
finite affine points (`g • t j ≠ ∞` for all `j : Fin 3`). -/
noncomputable def finiteMaskFinset [DecidableEq K] (t : Fin 3 ↪ OnePoint K) : Finset PGL(2, K) := by
  classical
  let _ : Fintype PGL(2, K) := Fintype.ofFinite PGL(2, K)
  exact Finset.univ.filter fun g : PGL(2, K) ↦ ∀ j : Fin 3, g • t j ≠ (OnePoint.infty : OnePoint K)

/-- Membership in `finiteMaskFinset t` characterizes transformations keeping all three points
finite. -/
theorem mem_finiteMaskFinset_iff [DecidableEq K] (t : Fin 3 ↪ OnePoint K) (g : PGL(2, K)) :
    g ∈ finiteMaskFinset t ↔ ∀ j : Fin 3, g • t j ≠ (OnePoint.infty : OnePoint K) := by
  classical
  simp [finiteMaskFinset]

omit [Field K] in
/-- When `3 ≤ Fintype.card K`, the type `Fin 3 ↪ K` of distinct affine triples is nonempty. -/
theorem nonempty_affineTriple_of_three_le_card (h3 : 3 ≤ Fintype.card K) :
    Nonempty (Fin 3 ↪ K) :=
  ⟨(Fin.castLEEmb h3).trans (Fintype.equivFin K).symm.toEmbedding⟩

/-- Restriction of `pglMaskEquiv t` to transformations keeping all three points finite yields a
bijection `{ g : PGL(2, K) // g ∈ finiteMaskFinset t } ≃ (Fin 3 ↪ K)`. -/
noncomputable def finiteMaskEquiv [DecidableEq K] (t : Fin 3 ↪ OnePoint K) :
    { g : PGL(2, K) // g ∈ finiteMaskFinset t } ≃ (Fin 3 ↪ K) where
  toFun g :=
    ⟨fun j ↦ onePointToAffine (g.1 • t j), by
      intro i j hij
      have hg : ∀ k : Fin 3, g.1 • t k ≠ (OnePoint.infty : OnePoint K) :=
        (mem_finiteMaskFinset_iff t g.1).mp g.2
      have hgi : ((onePointToAffine (g.1 • t i) : K) : OnePoint K) = g.1 • t i :=
        coe_onePointToAffine (hg i)
      have hgj : ((onePointToAffine (g.1 • t j) : K) : OnePoint K) = g.1 • t j :=
        coe_onePointToAffine (hg j)
      have heq : g.1 • t i = g.1 • t j := by
        dsimp only at hij
        rw [← hgi, ← hgj, hij]
      exact t.injective (smul_left_cancel g.1 heq)⟩
  invFun w :=
    ⟨(pglMaskEquiv t).symm (affineToProjectiveTriple w), by
      rw [mem_finiteMaskFinset_iff]
      intro j
      have h := congrArg (fun e : Fin 3 ↪ OnePoint K ↦ e j)
        ((pglMaskEquiv t).apply_symm_apply (affineToProjectiveTriple w))
      rw [pglMaskEquiv_apply] at h
      change ((pglMaskEquiv t).symm (affineToProjectiveTriple w)) • t j = (w j : OnePoint K) at h
      rw [h]
      exact OnePoint.coe_ne_infty (w j)⟩
  left_inv g := by
    apply Subtype.ext
    apply (pglMaskEquiv t).injective
    dsimp only
    rw [(pglMaskEquiv t).apply_symm_apply]
    ext j
    rw [pglMaskEquiv_apply]
    have hg : ∀ k : Fin 3, g.1 • t k ≠ (OnePoint.infty : OnePoint K) :=
      (mem_finiteMaskFinset_iff t g.1).mp g.2
    exact coe_onePointToAffine (hg j)
  right_inv w := by
    ext j
    have h := congrArg (fun e : Fin 3 ↪ OnePoint K ↦ e j)
      ((pglMaskEquiv t).apply_symm_apply (affineToProjectiveTriple w))
    rw [pglMaskEquiv_apply] at h
    change ((pglMaskEquiv t).symm (affineToProjectiveTriple w)) • t j = (w j : OnePoint K) at h
    change onePointToAffine (((pglMaskEquiv t).symm (affineToProjectiveTriple w)) • t j) = w j
    rw [h]
    rfl

/-- When `3 ≤ Fintype.card K`, `finiteMaskFinset t` is nonempty for every distinct triple `t`. -/
theorem finiteMaskFinset_nonempty [DecidableEq K] (h3 : 3 ≤ Fintype.card K)
    (t : Fin 3 ↪ OnePoint K) : (finiteMaskFinset t).Nonempty := by
  obtain ⟨w⟩ := nonempty_affineTriple_of_three_le_card h3
  exact ⟨((finiteMaskEquiv t).symm w).1, ((finiteMaskEquiv t).symm w).2⟩

/-- **Finite-output conditioned uniformity**: when `3 ≤ Fintype.card K` and `g ∈ PGL(2, K)` is
sampled uniformly conditioned on keeping all three masked points finite in `K` (`main.tex:301`),
the resulting affine triple `(z̃₁, z̃₂, z̃₃) ∈ Fin 3 ↪ K` is exact uniform on `Fin 3 ↪ K`,
completely independent of `t` and of the invariant `I`. -/
theorem finiteMaskedTriple_eq_uniform [DecidableEq K] (h3 : 3 ≤ Fintype.card K)
    (t : Fin 3 ↪ OnePoint K) :
    let hne := finiteMaskFinset_nonempty h3 t
    let instNeK : Nonempty (Fin 3 ↪ K) := nonempty_affineTriple_of_three_le_card h3
    (@Cslib.Probability.PMF.uniformOfFintype
        { g : PGL(2, K) // g ∈ finiteMaskFinset t } _
        ⟨⟨hne.choose, hne.choose_spec⟩⟩).map (finiteMaskEquiv t) =
      @Cslib.Probability.PMF.uniformOfFintype (Fin 3 ↪ K) _ instNeK := by
  intro hne instNeK
  exact @Cslib.Probability.PMF.uniformOfFintype_map_equiv
    { g : PGL(2, K) // g ∈ finiteMaskFinset t } (Fin 3 ↪ K)
    _ _ ⟨⟨hne.choose, hne.choose_spec⟩⟩ instNeK (finiteMaskEquiv t)

end UniformMasking

/-! ### Main Theorem: Invariant Indistinguishability (`main.tex:369-398`) -/

section MainTheorem

/-- A valid cross-ratio session quadruple `(z₁, z₂, z₃, z₄)` on `OnePoint K` satisfying
`CR(z₁, z₂; z₃, z₄) = I` with pairwise distinct `(z₁, z₂, z₃)` (`main.tex:291-297, 370-373`). -/
@[ext]
structure ValidCrossRatioSession (K : Type*) [Field K] [DecidableEq K] (I : Kˣ) where
  /-- Ordered triple `(z₁, z₂, z₃)` of pairwise distinct points on `OnePoint K`. -/
  triple : Fin 3 ↪ OnePoint K
  /-- Hidden fourth point `z₄ ∈ OnePoint K`. -/
  z₄ : OnePoint K
  /-- Cross-ratio identity `CR(z₁, z₂; z₃, z₄) = I`. -/
  crossRatio_eq : projectiveCR (triple 0) (triple 1) (triple 2) z₄ = ((I : K) : OnePoint K)

/-- For every field `K` and every unit `I : Kˣ`, there exists a valid projective session
(`(∞, 0, 1, I)`). -/
def ValidCrossRatioSession.canonical (K : Type*) [Field K] [DecidableEq K] (I : Kˣ) :
    ValidCrossRatioSession K I where
  triple := inftyZeroOneTriple K
  z₄ := ((I : K) : OnePoint K)
  crossRatio_eq := projectiveCR_inftyZeroOneTriple ((I : K) : OnePoint K)

variable {K : Type*} [Field K]

/-- Construct a `ValidCrossRatioSession K I` from four affine points `z₁, z₂, z₃, z₄ ∈ K`
satisfying the affine cross-ratio identity `affineCR z₁ z₂ z₃ z₄ = I`. -/
def ValidCrossRatioSession.ofAffine [DecidableEq K] {I : Kˣ} {z₁ z₂ z₃ z₄ : K}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) (h41 : z₄ ≠ z₁)
    (hCR : affineCR z₁ z₂ z₃ z₄ = (I : K)) : ValidCrossRatioSession K I where
  triple := ⟨![(z₁ : OnePoint K), z₂, z₃], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  z₄ := (z₄ : OnePoint K)
  crossRatio_eq := by
    change projectiveCR (z₁ : OnePoint K) z₂ z₃ z₄ = ((I : K) : OnePoint K)
    rw [projectiveCR_coe h12 h13 h23 h41, hCR]

/-- For every finite field `K` with `4 ≤ Fintype.card K` (in particular every prime field `ZMod M`
with `M ≥ 5`) and every `I : Kˣ`, there exists an explicit affine `ValidCrossRatioSession K I`
with all four points finite in `K` (and all four pairwise distinct whenever `(I : K) ≠ 1`). -/
theorem exists_validAffineCrossRatioSession [Fintype K] (h4 : 4 ≤ Fintype.card K) (I : Kˣ) :
    ∃ (z₁ z₂ z₃ z₄ : K),
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧ z₄ ≠ z₁ ∧
      ((I : K) ≠ 1 → z₄ ≠ z₂ ∧ z₄ ≠ z₃) ∧
      affineCR z₁ z₂ z₃ z₄ = (I : K) := by
  classical
  let bad : Finset K :=
    if (I : K) = 1 then {0, 1} else {0, 1, (I : K) / ((I : K) - 1)}
  have hbadCard : bad.card ≤ 3 := by
    by_cases hI : (I : K) = 1
    · simp only [bad, hI, ↓reduceIte]
      exact (Finset.card_insert_le _ _).trans (by simp)
    · simp only [bad, hI, ↓reduceIte]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hlt : bad.card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨z₃, _, hz₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have h03 : (0 : K) ≠ z₃ := by
    intro h
    apply hz₃
    subst h
    by_cases hI : (I : K) = 1 <;> simp [bad, hI]
  have h13 : (1 : K) ≠ z₃ := by
    intro h
    apply hz₃
    subst h
    by_cases hI : (I : K) = 1 <;> simp [bad, hI]
  have hden : ((0 : K) - z₃) - (I : K) * (1 - z₃) ≠ 0 := by
    by_cases hI : (I : K) = 1
    · rw [hI]
      have heq : (0 - z₃) - (1 : K) * (1 - z₃) = -1 := by ring
      rw [heq]
      exact neg_ne_zero.mpr one_ne_zero
    · intro hzero
      have hIsub : (I : K) - 1 ≠ 0 := sub_ne_zero.mpr hI
      have hz3eq : z₃ = (I : K) / ((I : K) - 1) := by
        rw [eq_div_iff hIsub]
        linear_combination hzero
      apply hz₃
      simp [bad, hI, hz3eq]
  refine ⟨0, 1, z₃, recoverZ4 0 1 z₃ (I : K), zero_ne_one, h03, h13,
    recoverZ4_ne_z1 zero_ne_one h03 hden, fun hI1 ↦
      ⟨recoverZ4_ne_z2 zero_ne_one h13 I.ne_zero hden,
        recoverZ4_ne_z3 h03 h13 hI1 hden⟩,
    affineCR_recoverZ4 zero_ne_one h03 h13 hden⟩

/-- The observable `N`-session transcript distribution for a fixed sequence of `N` valid
cross-ratio sessions (`main.tex:374-379`): each `f_i ∈ PGL(2, K)` is chosen independently and
uniformly, and the adversary observes only `(f_i • z₁⁽ⁱ⁾, f_i • z₂⁽ⁱ⁾, f_i • z₃⁽ⁱ⁾)_{i=1}^N`. -/
noncomputable def maskedSessionTranscript [Fintype K] [DecidableEq K] {I : Kˣ} {N : ℕ}
    (sessions : Fin N → ValidCrossRatioSession K I) :
    PMF (Fin N → (Fin 3 ↪ OnePoint K)) :=
  (uniformPGLVec K N).map fun fs i ↦ fs i • (sessions i).triple

/-- **Core distribution theorem (`main.tex:393-397`)**: for ANY invariant `I ∈ Kˣ`, ANY session
count `N : ℕ`, and ANY sequence of `N` valid cross-ratio sessions for `I`, the observable masked
transcript distribution equals `uniformDistinctTripleVec K N`, completely independent of `I`. -/
theorem maskedSessionTranscript_eq_uniform [Fintype K] [DecidableEq K] {I : Kˣ} {N : ℕ}
    (sessions : Fin N → ValidCrossRatioSession K I) :
    maskedSessionTranscript sessions = uniformDistinctTripleVec K N :=
  multiSession_maskedTriple_eq_uniform fun i ↦ (sessions i).triple

/-- Even when Alice samples the `N` valid sessions from an arbitrary `I`-dependent distribution
`μ : PMF (Fin N → ValidCrossRatioSession K I)`, the observable masked transcript distribution
remains `uniformDistinctTripleVec K N`, completely independent of `I` and `μ`. -/
theorem maskedRandomTranscript_eq_uniform [Fintype K] [DecidableEq K] {I : Kˣ} {N : ℕ}
    (μ : PMF (Fin N → ValidCrossRatioSession K I)) :
    μ.bind maskedSessionTranscript = uniformDistinctTripleVec K N := by
  calc
    μ.bind maskedSessionTranscript
      = μ.bind (fun _ ↦ uniformDistinctTripleVec K N) := by
          congr 1
          funext s
          exact maskedSessionTranscript_eq_uniform s
    _ = uniformDistinctTripleVec K N := PMF.bind_const μ _

/-- **Exact transcript indistinguishability (`main.tex:369-398`)**: for any two invariants
`I₀, I₁ ∈ Kˣ`, any `N : ℕ`, and any valid session sequences `s₀, s₁`, the observable masked
transcript distributions are identical, have zero statistical distance (`StatisticallyClose ... 0`),
and are `0`-close in `Cslib.Probability.CloseTo`. -/
theorem invariant_indistinguishability_statisticallyClose [Fintype K] [DecidableEq K]
    {I₀ I₁ : Kˣ} {N : ℕ}
    (s₀ : Fin N → ValidCrossRatioSession K I₀)
    (s₁ : Fin N → ValidCrossRatioSession K I₁) :
    maskedSessionTranscript s₀ = maskedSessionTranscript s₁ ∧
      Cslib.Probability.PMF.StatisticallyClose
        (maskedSessionTranscript s₀) (maskedSessionTranscript s₁) 0 ∧
      Cslib.Probability.CloseTo
        (maskedSessionTranscript s₀) (maskedSessionTranscript s₁) 0 := by
  have heq : maskedSessionTranscript s₀ = maskedSessionTranscript s₁ := by
    rw [maskedSessionTranscript_eq_uniform, maskedSessionTranscript_eq_uniform]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact Cslib.Probability.PMF.StatisticallyClose.refl _
  · rw [heq]
    exact Cslib.Probability.CloseTo.refl _

/-- **Zero distinguishing advantage (`main.tex:369-381`)**: for ANY (possibly randomized,
computationally unbounded) distinguisher `A : (Fin N → (Fin 3 ↪ OnePoint K)) → PMF Bool`, the
distinguishing advantage between ANY two invariants `I₀, I₁ ∈ Kˣ` is identically `0`, for any
number of sessions `N`. -/
theorem invariant_indistinguishability_advantage_zero [Fintype K] [DecidableEq K]
    {I₀ I₁ : Kˣ} {N : ℕ}
    (s₀ : Fin N → ValidCrossRatioSession K I₀)
    (s₁ : Fin N → ValidCrossRatioSession K I₁)
    (A : (Fin N → (Fin 3 ↪ OnePoint K)) → PMF Bool) :
    Cslib.Crypto.Game.advantage
      ((maskedSessionTranscript s₀).bind A)
      ((maskedSessionTranscript s₁).bind A) = 0 := by
  rw [(invariant_indistinguishability_statisticallyClose s₀ s₁).1]
  exact Cslib.Crypto.Game.advantage_self _

/-- **Asymptotic indistinguishability (`main.tex:369-381`, `Cslib.Crypto.Game.Indistinguishable`)**:
for any sequence of prime moduli `M : ℕ → ℕ`, any (even unbounded) session-count schedule
`N : ℕ → ℕ`, any invariants `I₀, I₁`, any valid session sequences `s₀, s₁`, and ANY adversary
admissibility class `Admissible` (in particular polynomial-time adversaries), the masked
transcript games for `I₀` and `I₁` are `Cslib.Crypto.Game.Indistinguishable` (with exact zero
advantage at every security parameter `n`). -/
theorem invariant_indistinguishability_asymptotic
    (M : ℕ → ℕ) [∀ n, Fact (M n).Prime]
    (N : ℕ → ℕ)
    (I₀ I₁ : ∀ n, (ZMod (M n))ˣ)
    (s₀ : ∀ n, Fin (N n) → ValidCrossRatioSession (ZMod (M n)) (I₀ n))
    (s₁ : ∀ n, Fin (N n) → ValidCrossRatioSession (ZMod (M n)) (I₁ n))
    {Adversary : Type*}
    (run : Adversary → ∀ n, (Fin (N n) → (Fin 3 ↪ OnePoint (ZMod (M n)))) → PMF Bool)
    (Admissible : Adversary → Prop) :
    Cslib.Crypto.Game.Indistinguishable
      (fun adv n ↦ (maskedSessionTranscript (s₀ n)).bind (run adv n))
      (fun adv n ↦ (maskedSessionTranscript (s₁ n)).bind (run adv n))
      Admissible := by
  intro adv _
  have hzero : (fun n ↦ Cslib.Crypto.Game.advantage
      ((maskedSessionTranscript (s₀ n)).bind (run adv n))
      ((maskedSessionTranscript (s₁ n)).bind (run adv n))) = fun _ ↦ 0 := by
    funext n
    exact invariant_indistinguishability_advantage_zero (s₀ n) (s₁ n) (run adv n)
  rw [hzero]
  exact Cslib.Crypto.negligible_zero

/-- **Bayesian posterior independence (`main.tex:395-397`)**: for any prior distribution `prior` on
the invariant `I ∈ Kˣ`, conditioning on ANY observed `N`-session masked transcript `T` leaves the
posterior identically equal to `prior`. -/
theorem invariant_posterior_eq_prior [Fintype K] [DecidableEq K] {N : ℕ}
    (prior : PMF Kˣ)
    (s : ∀ I : Kˣ, Fin N → ValidCrossRatioSession K I)
    (T : Fin N → (Fin 3 ↪ OnePoint K))
    (hT : T ∈ (prior.bind fun I ↦ maskedSessionTranscript (s I)).support) :
    Cslib.Probability.PMF.posteriorDist prior (fun I ↦ maskedSessionTranscript (s I)) T hT =
      prior :=
  Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist prior
    (fun I ↦ maskedSessionTranscript (s I))
    (fun I₀ I₁ ↦ (invariant_indistinguishability_statisticallyClose (s I₀) (s I₁)).1) T hT

/-! ### Invariant recovery game, exact probability `1 / (M - 1)`, and negligibility -/

/-- The invariant recovery game for a prior `prior : PMF Kˣ` and an arbitrary randomized recovery
adversary `R` observing `N` independently masked triples (`main.tex:370-381`). -/
noncomputable def invariantRecoveryGameWithPrior [Fintype K] [DecidableEq K] {N : ℕ}
    (prior : PMF Kˣ)
    (s : ∀ I : Kˣ, Fin N → ValidCrossRatioSession K I)
    (R : (Fin N → (Fin 3 ↪ OnePoint K)) → PMF Kˣ) : Cslib.Crypto.Game :=
  prior.bind fun I ↦
    (maskedSessionTranscript (s I)).bind fun T ↦
      (R T).map fun I' ↦ decide (I' = I)

end MainTheorem

section RecoveryAndCommitment

/-- The invariant recovery game when `I` is drawn uniformly from `Kˣ`. -/
noncomputable def invariantRecoveryGame (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {N : ℕ}
    (s : ∀ I : Kˣ, Fin N → ValidCrossRatioSession K I)
    (R : (Fin N → (Fin 3 ↪ OnePoint K)) → PMF Kˣ) : Cslib.Crypto.Game :=
  invariantRecoveryGameWithPrior (Cslib.Probability.PMF.uniformOfFintype Kˣ) s R

/-- Helper evaluating the recovery probability of a fixed `I : Kˣ` given masked transcript `s I`. -/
private theorem recovery_inner_eval {K : Type*} [Field K] [Fintype K] [DecidableEq K] {N : ℕ}
    (s : ∀ I : Kˣ, Fin N → ValidCrossRatioSession K I)
    (R : (Fin N → (Fin 3 ↪ OnePoint K)) → PMF Kˣ) (I : Kˣ) :
    ((maskedSessionTranscript (s I)).bind fun T ↦
        (R T).map fun I' ↦ decide (I' = I)) true =
      ∑ T : Fin N → (Fin 3 ↪ OnePoint K), uniformDistinctTripleVec K N T * R T I := by
  rw [maskedSessionTranscript_eq_uniform, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  rw [PMF.map_apply, tsum_eq_single I]
  · simp
  · intro I' hI'
    simp [hI']

/-- For any prior `prior : PMF Kˣ`, any valid session family `s`, and any recovery adversary `R`,
if `prior I ≤ c` for all `I`, the adversary's success probability is at most `c`. -/
theorem invariantRecoveryGameWithPrior_true_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {N : ℕ}
    (prior : PMF Kˣ)
    (s : ∀ I : Kˣ, Fin N → ValidCrossRatioSession K I)
    (R : (Fin N → (Fin 3 ↪ OnePoint K)) → PMF Kˣ)
    {c : ℝ≥0∞} (hc : ∀ I : Kˣ, prior I ≤ c) :
    invariantRecoveryGameWithPrior prior s R true ≤ c := by
  let U := uniformDistinctTripleVec K N
  rw [invariantRecoveryGameWithPrior, PMF.bind_apply, tsum_fintype]
  simp_rw [recovery_inner_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hR (T : Fin N → (Fin 3 ↪ OnePoint K)) : ∑ I : Kˣ, R T I = 1 := by
    simpa [tsum_fintype] using (R T).tsum_coe
  have hU : ∑ T : Fin N → (Fin 3 ↪ OnePoint K), U T = 1 := by
    simpa [tsum_fintype] using U.tsum_coe
  calc
    ∑ T : Fin N → (Fin 3 ↪ OnePoint K), ∑ I : Kˣ, prior I * (U T * R T I)
      ≤ ∑ T : Fin N → (Fin 3 ↪ OnePoint K), ∑ I : Kˣ, c * (U T * R T I) :=
        Finset.sum_le_sum fun T _ ↦ Finset.sum_le_sum fun I _ ↦ mul_le_mul_left (hc I) _
    _ = ∑ T : Fin N → (Fin 3 ↪ OnePoint K), c * U T * ∑ I : Kˣ, R T I := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ (mul_assoc c (U T) (R T I)).symm
    _ = c * ∑ T : Fin N → (Fin 3 ↪ OnePoint K), U T := by
        simp_rw [hR, mul_one, ← Finset.mul_sum]
    _ = c := by rw [hU, mul_one]

/-- **Exact invariant recovery probability over any finite field `K`**: when `I` is chosen uniformly
from `Kˣ`, ANY (even randomized, computationally unbounded) recovery adversary `R` observing `N`
masked triples recovers `I` with exact probability `(Fintype.card Kˣ)⁻¹`. -/
theorem invariant_recovery_prob_eq_inv_card (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {N : ℕ}
    (s : ∀ I : Kˣ, Fin N → ValidCrossRatioSession K I)
    (R : (Fin N → (Fin 3 ↪ OnePoint K)) → PMF Kˣ) :
    Cslib.Crypto.Game.succProbability (invariantRecoveryGame K s R) =
      (Fintype.card Kˣ : ℝ≥0)⁻¹ := by
  let U := uniformDistinctTripleVec K N
  have htrue : invariantRecoveryGame K s R true = (Fintype.card Kˣ : ℝ≥0∞)⁻¹ := by
    rw [invariantRecoveryGame, invariantRecoveryGameWithPrior, PMF.bind_apply, tsum_fintype]
    simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, recovery_inner_eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hR (T : Fin N → (Fin 3 ↪ OnePoint K)) : ∑ I : Kˣ, R T I = 1 := by
      simpa [tsum_fintype] using (R T).tsum_coe
    have hU : ∑ T : Fin N → (Fin 3 ↪ OnePoint K), U T = 1 := by
      simpa [tsum_fintype] using U.tsum_coe
    calc
      ∑ T : Fin N → (Fin 3 ↪ OnePoint K),
          ∑ I : Kˣ, (Fintype.card Kˣ : ℝ≥0∞)⁻¹ * (U T * R T I)
        = ∑ T : Fin N → (Fin 3 ↪ OnePoint K),
            (Fintype.card Kˣ : ℝ≥0∞)⁻¹ * U T * ∑ I : Kˣ, R T I := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ ↦
            (mul_assoc ((Fintype.card Kˣ : ℝ≥0∞)⁻¹) (U T) (R T I)).symm
      _ = (Fintype.card Kˣ : ℝ≥0∞)⁻¹ * ∑ T : Fin N → (Fin 3 ↪ OnePoint K), U T := by
          simp_rw [hR, mul_one, ← Finset.mul_sum]
      _ = (Fintype.card Kˣ : ℝ≥0∞)⁻¹ := by rw [hU, mul_one]
  rw [Cslib.Crypto.Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **Exact invariant recovery probability over `ZMod M` for prime `M` (`main.tex:369-381`)**:
for any prime modulus `M`, any session count `N`, and any recovery adversary `R`, the success
probability of recovering a uniformly random `I ∈ (ZMod M)ˣ` is exactly `1 / (M - 1)`. -/
theorem invariant_recovery_prob_zmod (M : ℕ) [Fact M.Prime] {N : ℕ}
    (s : ∀ I : (ZMod M)ˣ, Fin N → ValidCrossRatioSession (ZMod M) I)
    (R : (Fin N → (Fin 3 ↪ OnePoint (ZMod M))) → PMF (ZMod M)ˣ) :
    Cslib.Crypto.Game.succProbability (invariantRecoveryGame (ZMod M) s R) =
      ((M - 1 : ℕ) : ℝ≥0)⁻¹ := by
  rw [invariant_recovery_prob_eq_inv_card, ZMod.card_units M]

/-- **Asymptotic negligibility of invariant recovery (`main.tex:369-381`)**: for any family of
prime moduli `M(n) > 2 ^ n` (e.g., `n`-bit / 256-bit primes), any unbounded session count `N(n)`,
and any recovery adversary family `R(n)`, the recovery success probability is
`Cslib.Crypto.Negligible`. -/
theorem invariant_recovery_negligible
    (M : ℕ → ℕ) [∀ n, Fact (M n).Prime]
    (hLarge : ∀ n, 2 ^ n < M n)
    (N : ℕ → ℕ)
    (s : ∀ n (I : (ZMod (M n))ˣ), Fin (N n) → ValidCrossRatioSession (ZMod (M n)) I)
    (R : ∀ n, (Fin (N n) → (Fin 3 ↪ OnePoint (ZMod (M n)))) → PMF (ZMod (M n))ˣ) :
    Cslib.Crypto.Negligible
      (fun n ↦ Cslib.Crypto.Game.succProbability
        (invariantRecoveryGame (ZMod (M n)) (s n) (R n))) := by
  have hgeom : Cslib.Crypto.Negligible (fun n : ℕ ↦ ((2 : ℝ≥0)⁻¹) ^ n) :=
    Cslib.Crypto.negligible_geometric (by norm_num)
  refine Cslib.Crypto.negligible_of_le hgeom fun n ↦ ?_
  rw [invariant_recovery_prob_zmod]
  have hpow : (2 : ℕ) ^ n ≤ M n - 1 := Nat.le_sub_one_of_lt (hLarge n)
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  rw [inv_pow]
  exact inv_anti₀ hpos (by exact_mod_cast hpow)

/-- **Sharpness: necessity of hiding `z₄` (`main.tex:380, 393-395`)**: if the masked fourth point
`f • z₄` is also revealed alongside `(f • z₁, f • z₂, f • z₃)`, then computing `projectiveCR` on
the masked quadruple recovers `I` deterministically with probability `1` for every `f ∈ PGL(2, K)`.
-/
theorem fourthPoint_reveals_invariant {K : Type*} [Field K] [DecidableEq K] {I : Kˣ}
    (session : ValidCrossRatioSession K I) (f : PGL(2, K)) :
    projectiveCR (f • session.triple 0) (f • session.triple 1) (f • session.triple 2)
      (f • session.z₄) = ((I : K) : OnePoint K) := by
  rw [projectiveCR_smul, session.crossRatio_eq]

/-! ### Section 5.2: Projective-Masking Commitment Scheme (`main.tex:480-491`) -/

/-- The unkeyed projective-masking commitment scheme of Section 5.2 (`main.tex:480-491`), packaged
in `Cslib.Crypto.Protocols.Commitment.Scheme`: to commit to `I ∈ Kˣ`, sample uniform
`g ∈ PGL(2, K)`, publish the masked triple `g • (∞, 0, 1)` as commitment, and retain the masked
fourth point `g • I` as opening. -/
noncomputable def crossRatioCommitment (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Cslib.Crypto.Protocols.Commitment.Scheme Kˣ (Fin 3 ↪ OnePoint K) (OnePoint K) where
  commit I := (uniformPGL K).map fun g ↦ (g • inftyZeroOneTriple K, g • ((I : K) : OnePoint K))
  verify I c o := by
    classical
    exact decide (projectiveCR (c 0) (c 1) (c 2) o = ((I : K) : OnePoint K))
  correct I c o hmem := by
    classical
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨g, _, hpair⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    simp only [decide_eq_true_eq]
    change projectiveCR (g • inftyZeroOneTriple K 0) (g • inftyZeroOneTriple K 1)
      (g • inftyZeroOneTriple K 2) (g • ((I : K) : OnePoint K)) = ((I : K) : OnePoint K)
    rw [projectiveCR_smul, projectiveCR_inftyZeroOneTriple]

/-- **Section 5.2 perfect hiding**: `crossRatioCommitment K` is `PerfectlyHiding` in `Cslib`,
because every message `I ∈ Kˣ` induces the exact same uniform commitment distribution on
`Fin 3 ↪ OnePoint K`. -/
theorem crossRatioCommitment_perfectlyHiding {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    (crossRatioCommitment K).PerfectlyHiding := by
  intro I₀ I₁
  have hdist (I : Kˣ) : (crossRatioCommitment K).commitmentDist I = uniformDistinctTriple K := by
    change ((crossRatioCommitment K).commit I).map Prod.fst = uniformDistinctTriple K
    rw [crossRatioCommitment, PMF.map_comp]
    exact singleSession_maskedTriple_eq_uniform (inftyZeroOneTriple K)
  rw [hdist I₀, hdist I₁]

/-- **Necessity of hash binding for Section 5.2 commitments (`main.tex:487`)**: without an auxiliary
binding hash or secret `S`, the pure projective-masking commitment is NOT `PerfectlyBinding` when
`3 ≤ Fintype.card K`, since any commitment `c` can be opened to any `I ∈ Kˣ`. -/
theorem crossRatioCommitment_not_perfectlyBinding {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (h3 : 3 ≤ Fintype.card K) : ¬ (crossRatioCommitment K).PerfectlyBinding := by
  intro hbind
  have h2 : 2 ≤ Fintype.card Kˣ := by
    rw [Fintype.card_units]
    omega
  obtain ⟨I₀, I₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Kˣ)
  have hmemOne : (1 : PGL(2, K)) ∈ (uniformPGL K).support := by
    rw [PMF.mem_support_iff, uniformPGL_apply]
    have hcard : 0 < Fintype.card K ^ 3 - Fintype.card K := by
      have hk2 : 2 ≤ Fintype.card K := by omega
      have hlt : Fintype.card K < Fintype.card K ^ 3 := by
        nlinarith [pow_two (Fintype.card K), pow_succ (Fintype.card K) 2]
      omega
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hacc (I : Kˣ) :
      (crossRatioCommitment K).Accepts I (inftyZeroOneTriple K) ((I : K) : OnePoint K) := by
    apply (crossRatioCommitment K).accepts_of_mem_support
    change (inftyZeroOneTriple K, ((I : K) : OnePoint K)) ∈
      ((uniformPGL K).map fun g ↦ (g • inftyZeroOneTriple K, g • ((I : K) : OnePoint K))).support
    rw [PMF.mem_support_map_iff]
    exact ⟨1, hmemOne, by simp⟩
  exact hne (hbind (inftyZeroOneTriple K) I₀ ((I₀ : K) : OnePoint K) I₁ ((I₁ : K) : OnePoint K)
    (hacc I₀) (hacc I₁))

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witness -/

/-- Concrete non-degenerate prime-field witness (`M = 5`, `N = 2` sessions, two distinct
nontrivial invariants `I₀ = 2 ≠ I₁ = 3` in `(ZMod 5)ˣ`, all 4 points finite and distinct in every
session) instantiating the main indistinguishability and recovery theorems simultaneously. -/
theorem projectiveMaskingSecurity_nonvacuity_zmod5 :
    ∃ (_ : Fact (Nat.Prime 5))
      (I₀ I₁ : (ZMod 5)ˣ)
      (s₀ : Fin 2 → ValidCrossRatioSession (ZMod 5) I₀)
      (s₁ : Fin 2 → ValidCrossRatioSession (ZMod 5) I₁),
      I₀ ≠ I₁ ∧ (I₀ : ZMod 5) ≠ 1 ∧ (I₁ : ZMod 5) ≠ 1 ∧
      maskedSessionTranscript s₀ = maskedSessionTranscript s₁ ∧
      (∀ A : (Fin 2 → (Fin 3 ↪ OnePoint (ZMod 5))) → PMF Bool,
        Cslib.Crypto.Game.advantage
          ((maskedSessionTranscript s₀).bind A)
          ((maskedSessionTranscript s₁).bind A) = 0) := by
  let I₀ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let I₁ : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩
  have hne : I₀ ≠ I₁ := by decide
  have h21 : (I₀ : ZMod 5) ≠ 1 := by decide
  have h31 : (I₁ : ZMod 5) ≠ 1 := by decide
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : 4 ≤ Fintype.card (ZMod 5) := by
    rw [ZMod.card 5]
    decide
  obtain ⟨z₁, z₂, z₃, z₄, h12, h13, h23, h41, _, hCR0⟩ :=
    exists_validAffineCrossRatioSession (K := ZMod 5) hcard I₀
  obtain ⟨w₁, w₂, w₃, w₄, hw12, hw13, hw23, hw41, _, hCR1⟩ :=
    exists_validAffineCrossRatioSession (K := ZMod 5) hcard I₁
  let sess₀ : ValidCrossRatioSession (ZMod 5) I₀ :=
    ValidCrossRatioSession.ofAffine h12 h13 h23 h41 hCR0
  let sess₁ : ValidCrossRatioSession (ZMod 5) I₁ :=
    ValidCrossRatioSession.ofAffine hw12 hw13 hw23 hw41 hCR1
  refine ⟨h5, I₀, I₁, fun _ ↦ sess₀, fun _ ↦ sess₁, hne, h21, h31,
    (invariant_indistinguishability_statisticallyClose (fun _ ↦ sess₀) (fun _ ↦ sess₁)).1,
    fun A ↦ invariant_indistinguishability_advantage_zero (fun _ ↦ sess₀) (fun _ ↦ sess₁) A⟩

end RecoveryAndCommitment

end Papers.arxiv_2505_08115
