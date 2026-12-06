module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Towell, "The Beautiful Deception:
   How 256 Bits Pretend to be Infinity", arXiv:2510.12802, https://arxiv.org/abs/2510.12802.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import Papers.arxiv_2510_12802.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.PPT

/-!
# Cryptographic Security Theorems for `arXiv:2510.12802`

Formalizes the security results of Sections 2.1, 3, 4.2, 5, and 7 of Alexander Towell's
*"The Beautiful Deception: How 256 Bits Pretend to be Infinity"* (`arXiv:2510.12802`, compiled
`main.tex`).

## Main definitions

* `extractBlockBytes`: deterministic extraction of the leading byte (`8` bits) of each block from
  concatenated full-width digests.
* `xorFinitePRF`, `xorFiniteReduction`: finite keyed XOR PRF combiner and its exact reduction to
  any single component `i₀ : Fin m`.
* `xorMultiHashRealGame`, `xorMultiHashReduction`: word-level asymptotic multi-hash XOR PRF game
  and its oracle-PPT reduction to any single component `i₀ : Fin m`.

## Main results

* `collisionResistant_implies_keyedSecondPreimageResistant`: collision resistance implies keyed
  second pre-image resistance (`main.tex:76-89`).
* `oracleDigest_cache_card_le_length`, `oracleDigest_independent_agreement_prob`,
  `deterministic_prefix_agreement_prob`: unbounded cache growth and multi-instance disagreement
  of `OracleDigest` versus deterministic agreement of `LazyDigest` (`main.tex:150-169`).
* `lazyDigestBlockPrefix_indistinguishable`, `lazyDigestBlockPrefix_prg`,
  `lazyDigestBytePrefix_indistinguishable`, `lazyDigestBytePrefix_prg`: Theorem (Computational
  Indistinguishability) for both full-block and first-byte `LazyDigest` prefixes
  (`main.tex:207-211`).
* `xor_uniform_of_exists_uniform`, `prf_advantage_xorFinitePRF_eq`,
  `xorMultiHash_indistinguishable_prf`, `stream_xor_indistinguishable_left`,
  `ultraSecure_indistinguishable_of_any`: Theorem (XOR Security Amplification) at the
  information-theoretic, finite PRF, asymptotic oracle-PPT PRF, and compositional
  `UltraSecureLazyDigest` levels (`main.tex:412-414`, `481-490`).
* `rekeying_forward_security`, `hierarchical_domain_separation`,
  `sponge_xof_prefix_consistent`, `shake256_rate_and_capacity`,
  `sponge_collision_requires_capacity_or_inner_event`: security pillars for rekeying, hierarchical
  derivation, and sponge-based `LazyDigest` (`main.tex:236-297`, `424-474`).
-/

public section

namespace Papers.arxiv_2510_12802

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 2.1: Hash Resistance Hierarchy (`main.tex:76-89`) -/

/-- Collision resistance implies keyed second pre-image resistance (`main.tex:76-89`): any PPT
second pre-image finder yields a PPT collision finder with identical winning probability. -/
theorem collisionResistant_implies_keyedSecondPreimageResistant
    {H : List Bool → List Bool → List Bool} (hCR : CollisionResistant H) :
    KeyedSecondPreimageResistant H := by
  rw [keyedSecondPreimageResistant_iff]
  intro adversary hadv
  let finder : CollisionFinder := fun n k => do
    let x₁ ← BitString.sampleList n
    (fun x₂ => (x₁, x₂)) <$> adversary n (k, x₁)
  have hfinder : IsPPT (encPair encBits encBits) finder := by
    have h1 : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool => BitString.sampleList p.1) :=
      ComputableInPolyTime.sampleList (ComputableInPolyTime.fst encUnary encBits)
    have h2 : IsPPTOn (encPair (encPair encUnary encBits) encBits) (encPair encBits encBits)
        (fun p : (ℕ × List Bool) × List Bool =>
          (fun x₂ => (p.2, x₂)) <$> adversary p.1.1 (p.1.2, p.2)) := by
      have hadv' : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits
          (fun p : (ℕ × List Bool) × List Bool => adversary p.1.1 (p.1.2, p.2)) :=
        hadv.preprocess
          (prepare := fun p : (ℕ × List Bool) × List Bool => (p.1.1, (p.1.2, p.2)))
          (by fun_prop)
      exact hadv'.map_with (f := fun p x₂ => (p.2, x₂)) (by fun_prop)
    have hbind := h1.bind_with
      (second := fun (p : ℕ × List Bool) (x₁ : List Bool) =>
        (fun x₂ => (x₁, x₂)) <$> adversary p.1 (p.2, x₁)) h2
    exact hbind.isPPT
  have heq : ∀ n,
      ProbComp.eval (keyedSecondPreimageGame H adversary n) =
        ProbComp.eval (collisionGame H (fun _ _ => true) finder n) := by
    intro n
    rw [eval_keyedSecondPreimageGame]
    simp only [collisionGame, finder, isCollision,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, Bool.true_and]
    congr 1 with k : 1
    congr 1 with x₁ : 1
    congr 1 with x₂ : 1
    congr 1
    by_cases h : x₁ = x₂
    · subst h; simp
    · have h' : x₂ ≠ x₁ := Ne.symm h
      rw [bne, bne, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
  have hneg := hCR.negligible finder hfinder
  simpa only [heq] using hneg

/-! ### Section 3: `OracleDigest` Cache Growth and Disagreement (`main.tex:150-169`) -/

/-- **Unbounded cache lower bound for `OracleDigest`** (`main.tex:158`): the number of distinct
indices currently answered from a lazy random-oracle cache never exceeds `cache.length`, so
serving `q` distinct indices forces at least `q` stored entries. -/
theorem oracleDigest_cache_card_le_length {Query Value : Type} [Fintype Query] [BEq Query]
    [LawfulBEq Query] (cache : List (Query × Value)) :
    (Finset.univ.filter fun q : Query => (cache.lookup q).isSome = true).card ≤ cache.length :=
  RandomOracle.card_filter_lookup_isSome_le cache

/-- **Cache growth upper bound for `OracleDigest`** (`main.tex:158`): after at most `calls`
queries of size at most `maxSize`, the lazy memoization cache has length at most `calls` and
every cached query has size at most `maxSize`. -/
theorem oracleDigest_cache_length_le_queries {Query Value α : Type} [BEq Query]
    (distribution : Query → PMF Value) (program : OracleComp (fun _ : Query => Value) α)
    (size : Query → ℕ) (calls maxSize : ℕ)
    (hcalls : program.IsQueryBounded calls) (hsize : program.QueriesSatisfy (size · ≤ maxSize))
    (result : α) (cache : List (Query × Value))
    (hmem : (result, cache) ∈
      ((OracleComp.interpret (memoize distribution) program).run []).support) :
    cache.length ≤ calls ∧ ∀ entry ∈ cache, size entry.1 ≤ maxSize := by
  have hb := RandomOracle.memoize_cache_bounds distribution program size calls maxSize
    hcalls hsize [] cache result hmem
  refine ⟨by simpa using hb.1, fun entry hentry => ?_⟩
  rcases hb.2 entry hentry with hnil | ⟨hsz, _⟩
  · cases hnil
  · exact hsz

/-- **Multi-instance inconsistency of `OracleDigest`** (`main.tex:162-164`): two independent
random-oracle instances agree on their first `k` bytes (`8 * k` bits) with probability
`2 ^ (-(8 * k))`. -/
theorem oracleDigest_independent_agreement_prob (k : ℕ) :
    ((BitString.uniformList (8 * k)).bind fun x =>
      (BitString.uniformList (8 * k)).map fun y => decide (x = y)) true =
    ((2 ^ (8 * k) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hinner : ∀ x ∈ (BitString.uniformList (8 * k)).support,
      ((BitString.uniformList (8 * k)).map fun y => decide (x = y)) true =
        ((2 ^ (8 * k) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro x hx
    have hlen : x.length = 8 * k := BitString.length_of_mem_support_uniformList hx
    rw [PMF.map_apply, tsum_eq_single x]
    · simp only [decide_true, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
      unfold BitString.uniformList
      rw [PMF.map_apply]
      have hofFn : ∃ v : Fin (8 * k) → Bool, List.ofFn v = x :=
        ⟨fun i => x[i.val]'(by omega), List.ext_getElem (by simp [hlen]) (fun i hi _ => by simp)⟩
      obtain ⟨v, rfl⟩ := hofFn
      rw [tsum_eq_single v]
      · simp [PMF.uniformOfFintype_apply]
      · intro w hw
        have hne : List.ofFn v ≠ List.ofFn w := fun h => hw (List.ofFn_injective h).symm
        simp [hne]
    · intro y hy
      have hne : x ≠ y := Ne.symm hy
      simp [hne]
  rw [PMF.bind_apply]
  have hterm : ∀ x : List Bool,
      BitString.uniformList (8 * k) x *
        ((BitString.uniformList (8 * k)).map fun y => decide (x = y)) true =
      BitString.uniformList (8 * k) x * ((2 ^ (8 * k) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro x
    by_cases hx : x ∈ (BitString.uniformList (8 * k)).support
    · rw [hinner x hx]
    · rw [PMF.mem_support_iff, not_not] at hx
      simp [hx]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- In contrast to `OracleDigest`, two deterministic evaluations of any fixed-seed prefix `x`
(such as `lazyDigestBytePrefix`) agree with probability `1` (`main.tex:162-164`). -/
theorem deterministic_prefix_agreement_prob (x : List Bool) :
    ((PMF.pure x).bind fun a => (PMF.pure x).map fun b => decide (a = b)) true = 1 := by
  simp

/-! ### Section 4.2: Computational Indistinguishability (`main.tex:207-211`) -/

/-- **Computational Indistinguishability of full-block `LazyDigest`** (`main.tex:207-211`):
evaluating a PRF `h` at `ℓ n` efficiently computable distinct `inLen n`-bit indices produces an
output ensemble computationally indistinguishable from uniform `(ℓ n * outLen n)`-bit strings. -/
theorem lazyDigestBlockPrefix_indistinguishable
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : PseudorandomFunctionOver inLen outLen h)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ComputationallyIndistinguishable
      (generatorEnsemble (lazyDigestBlockPrefix h ℓ inLen x))
      (fun n => BitString.uniformList (ℓ n * outLen n)) :=
  indistinguishable_prgFromPRF hh x hx hout

/-- **Full-block `LazyDigest` is a cryptographic PRG** (`main.tex:207-211`) whenever
`n < ℓ n * outLen n`. -/
theorem lazyDigestBlockPrefix_prg
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : PseudorandomFunctionOver inLen outLen h)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hstretch : ∀ n, n < ℓ n * outLen n) :
    PseudorandomGenerator (lazyDigestBlockPrefix h ℓ inLen x) (fun n => ℓ n * outLen n) :=
  hh.toPRG x hx hstretch

/-- Deterministic projection extracting the first byte (`8` bits) from each of `count` blocks
of width `width` concatenated into `bits`. -/
@[nolint defsWithUnderscore]
def extractBlockBytes (count width : ℕ) (bits : List Bool) : List Bool :=
  (BitString.listRows count width bits).flatMap (List.take 8)

/-- Applying `extractBlockBytes` to `lazyDigestBlockPrefix` recovers `lazyDigestBytePrefix`
(`main.tex:188-189`). -/
theorem extractBlockBytes_lazyDigestBlockPrefix
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hlen : ∀ key query, query.length = inLen key.length →
      (h key query).length = outLen key.length)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (seed : List Bool) :
    extractBlockBytes (ℓ seed.length) (outLen seed.length)
      (lazyDigestBlockPrefix h ℓ inLen x seed) =
    lazyDigestBytePrefix h ℓ inLen x seed := by
  unfold extractBlockBytes
  rw [listRows_lazyDigestBlockPrefix hlen x seed, List.flatMap_map,
    lazyDigestBytePrefix_eq_flatMap_take]

/-- Applying `extractBlockBytes m w` to a uniform `(m * w)`-bit string with `8 ≤ w` yields a
uniform `(8 * m)`-bit string. -/
theorem uniformList_map_extractBlockBytes {m w : ℕ} (hw : 8 ≤ w) :
    (BitString.uniformList (m * w)).map (extractBlockBytes m w) =
      BitString.uniformList (8 * m) := by
  unfold extractBlockBytes
  change (BitString.uniformList (m * w)).map
      ((fun rows : List (List Bool) => rows.flatMap (List.take 8)) ∘ BitString.listRows m w) = _
  rw [← PMF.map_comp, BitString.uniformList_listRows, PMF.map_comp]
  have hflat : (fun rows : Fin m → BitString w =>
      (List.ofFn fun i => List.ofFn (rows i)).flatMap (List.take 8)) =
      (fun rows : Fin m → BitString w =>
        (List.ofFn fun i => (List.ofFn (rows i)).take 8).flatten) := by
    funext rows
    rw [List.flatten_eq_flatMap, show (List.ofFn fun i : Fin m => (List.ofFn (rows i)).take 8) =
        (List.ofFn fun i : Fin m => List.ofFn (rows i)).map (List.take 8) by
      rw [List.map_ofFn]; rfl, List.flatMap_map]
    rfl
  change (PMF.uniformOfFintype (Fin m → BitString w)).map
      (fun rows => (List.ofFn fun i => List.ofFn (rows i)).flatMap (List.take 8)) = _
  rw [hflat]
  have h := BitString.uniformOfFintype_map_flatten_take (m := m) (w := w)
    (fun _ => 8) (fun _ => hw)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] using h

/-- **Theorem (Computational Indistinguishability of byte-projected `LazyDigest`,
`main.tex:207-211`)**: if `h` is a PRF with output width `outLen n ≥ 8` and `x` is a
polynomial-time sequence of `ℓ n` distinct `inLen n`-bit indices, then the concatenated first-byte
prefix `lazyDigestBytePrefix h ℓ inLen x` (`h(seed || i)[0]`) is computationally indistinguishable
from a uniformly random `8 * ℓ n`-bit string. -/
theorem lazyDigestBytePrefix_indistinguishable
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : PseudorandomFunctionOver inLen outLen h)
    (hout8 : ∀ n, 8 ≤ outLen n)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ComputationallyIndistinguishable
      (generatorEnsemble (lazyDigestBytePrefix h ℓ inLen x))
      (fun n => BitString.uniformList (8 * ℓ n)) := by
  have hblock := lazyDigestBlockPrefix_indistinguishable hh x hx hout
  have hℓ : ComputableInPolyTime ℓ encUnary encUnary := by
    have hlen : (fun n => (List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)).length) = ℓ := by
      funext n; simp
    rw [← hlen]
    exact (ComputableInPolyTime.length encBits).comp hx
  have hextract : ComputableInPolyTime
      (fun p : ℕ × List Bool => extractBlockBytes (ℓ p.1) (outLen p.1) p.2)
      (encPair encUnary encBits) encBits := by
    unfold extractBlockBytes
    refine ComputableInPolyTime.flatMapToBitsWithInput
      (ComputableInPolyTime.bitsRowsWithInput
        (hℓ.comp (ComputableInPolyTime.fst encUnary encBits))
        (hout.comp (ComputableInPolyTime.fst encUnary encBits))
        (ComputableInPolyTime.snd encUnary encBits)) ?_
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.snd (encPair encUnary encBits) encBits)
      (ComputableInPolyTime.const 8)
  have hmapped := hblock.map (f := fun n bits => extractBlockBytes (ℓ n) (outLen n) bits) hextract
  have hleft : (fun n => (generatorEnsemble (lazyDigestBlockPrefix h ℓ inLen x) n).map
        (extractBlockBytes (ℓ n) (outLen n))) =
      generatorEnsemble (lazyDigestBytePrefix h ℓ inLen x) := by
    funext n
    refine (generatorEnsemble_postprocess (lazyDigestBlockPrefix h ℓ inLen x)
      (fun k bits => extractBlockBytes (ℓ k) (outLen k) bits) n).symm.trans ?_
    congr 1
    funext seed
    exact extractBlockBytes_lazyDigestBlockPrefix hh.length_eq x seed
  have hright : (fun n => (BitString.uniformList (ℓ n * outLen n)).map
        (extractBlockBytes (ℓ n) (outLen n))) =
      (fun n => BitString.uniformList (8 * ℓ n)) := by
    funext n
    exact uniformList_map_extractBlockBytes (hout8 n)
  rwa [hleft, hright] at hmapped

/-- **Byte-projected `LazyDigest` is a cryptographic PRG** (`main.tex:207-211`) whenever
`∀ n, n < 8 * ℓ n`. -/
theorem lazyDigestBytePrefix_prg
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : PseudorandomFunctionOver inLen outLen h)
    (hout8 : ∀ n, 8 ≤ outLen n)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hstretch : ∀ n, n < 8 * ℓ n) :
    PseudorandomGenerator (lazyDigestBytePrefix h ℓ inLen x) (fun n => 8 * ℓ n) := by
  have hpos : ∀ n, 0 < ℓ n := fun n => by
    have := hstretch n
    omega
  have hout : ComputableInPolyTime outLen encUnary encUnary := by
    have heq (n : ℕ) :
        outLen n = (h (List.replicate n false)
          ((List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)).headD [])).length := by
      have hhead :
          (List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)).headD [] =
            List.ofFn (x n ⟨0, hpos n⟩) := by
        simp only [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_ofFn, hpos n,
          ↓reduceDIte, Option.getD_some]
      rw [hhead]
      simpa only [List.length_replicate] using
        (hh.length_eq (List.replicate n false) (List.ofFn (x n ⟨0, hpos n⟩))
          (by simp only [List.length_ofFn, List.length_replicate])).symm
    simpa only [← heq, Function.comp_def] using ComputableInPolyTime.length_bits_comp
      (hh.polyTime.comp ((ComputableInPolyTime.bitsReplicate false).prod
        ((ComputableInPolyTime.headD []).comp hx)))
  exact PseudorandomGenerator.of_indistinguishable
    (computableInPolyTime_lazyDigestBytePrefix hh.polyTime hx)
    (length_lazyDigestBytePrefix hh.length_eq hout8 x)
    hstretch
    (lazyDigestBytePrefix_indistinguishable hh hout8 x hx hout)

/-! ### Section 7.2: Theorem (XOR Security Amplification, `main.tex:412-414`, `481-490`) -/

/-- **Information-theoretic XOR amplification** (`main.tex:412-414`): the sum (XOR) of `m`
independent random variables in any finite abelian group `G` is uniformly distributed on `G` as
soon as at least one component `i₀ : Fin m` is uniformly distributed on `G`. -/
theorem xor_uniform_of_exists_uniform {m : ℕ} {G : Type*} [Fintype G]
    [AddCommGroup G] (μ : Fin m → PMF G) (i₀ : Fin m)
    (hi₀ : μ i₀ = PMF.uniformOfFintype G) :
    (Probability.PMF.pi μ).map (fun x : Fin m → G => ∑ i, x i) =
      PMF.uniformOfFintype G := by
  classical
  have hsplit := Probability.PMF.pi_map_piEquivPiSubtypeProd (fun i : Fin m => i = i₀) μ
  let evalSum : ((i : {i : Fin m // i = i₀}) → G) × ((i : {i : Fin m // ¬i = i₀}) → G) → G :=
    fun p => p.1 ⟨i₀, rfl⟩ + ∑ j : {i : Fin m // ¬i = i₀}, p.2 j
  have hcomp : (fun x : Fin m → G => ∑ i, x i) =
      evalSum ∘ Equiv.piEquivPiSubtypeProd (fun i : Fin m => i = i₀) (fun _ => G) := by
    funext x
    simp only [Function.comp_apply, evalSum, Equiv.piEquivPiSubtypeProd_apply]
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)]
    congr 1
    exact Finset.sum_subtype (Finset.univ.erase i₀) (fun i => by simp) x
  rw [hcomp, ← PMF.map_comp, hsplit, PMF.map_bind]
  have hsingle : (Probability.PMF.pi fun i : {i : Fin m // i = i₀} => μ i.1).map
      (fun a => a ⟨i₀, rfl⟩) = PMF.uniformOfFintype G := by
    ext g
    rw [PMF.map_apply, ← hi₀]
    have hterm : ∀ a : {i : Fin m // i = i₀} → G,
        (if g = a ⟨i₀, rfl⟩ then
          Probability.PMF.pi (fun i : {i : Fin m // i = i₀} => μ i.1) a else 0) =
        if a = fun _ => g then μ i₀ g else 0 := by
      intro a
      by_cases ha : a = fun _ => g
      · subst ha
        simp only [↓reduceIte, Probability.PMF.pi_apply]
        rw [Finset.prod_eq_single ⟨i₀, rfl⟩]
        · intro b _ hb
          exact absurd (Subtype.ext b.2) hb
        · intro h
          exact absurd (Finset.mem_univ _) h
      · have hne : g ≠ a ⟨i₀, rfl⟩ := by
          intro h
          apply ha
          funext b
          rw [show b = ⟨i₀, rfl⟩ from Subtype.ext b.2, ← h]
        rw [ite_eq_right (fun h => absurd h hne), ite_eq_right (fun h => absurd h ha)]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  have hmap_inner : ∀ a : {i : Fin m // i = i₀} → G,
      ((Probability.PMF.pi fun i : {i : Fin m // ¬i = i₀} => μ i.1).map (a, ·)).map evalSum =
        (Probability.PMF.pi fun i : {i : Fin m // ¬i = i₀} => μ i.1).map
          (fun b => a ⟨i₀, rfl⟩ + ∑ j, b j) := by
    intro a
    rw [PMF.map_comp]
    rfl
  simp_rw [hmap_inner]
  have hswap : (Probability.PMF.pi fun i : {i : Fin m // i = i₀} => μ i.1).bind
      (fun a => (Probability.PMF.pi fun i : {i : Fin m // ¬i = i₀} => μ i.1).map
        (fun b => a ⟨i₀, rfl⟩ + ∑ j, b j)) =
      (Probability.PMF.pi fun i : {i : Fin m // ¬i = i₀} => μ i.1).bind fun b =>
        ((Probability.PMF.pi fun i : {i : Fin m // i = i₀} => μ i.1).map
          (fun a => a ⟨i₀, rfl⟩)).map (fun g => g + ∑ j, b j) := by
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
    congr 1 with b : 1
    simp only [PMF.bind_bind, PMF.pure_bind]
  have hpi_eq : (@Probability.PMF.pi {i : Fin m // i = i₀} (Subtype.fintype fun i => i = i₀)
      (fun _ => G) _ fun i => μ i.1) =
      (@Probability.PMF.pi {i : Fin m // i = i₀} (Fintype.subtypeEq i₀)
        (fun _ => G) _ fun i => μ i.1) := by
    ext a
    simp only [Probability.PMF.pi_apply]
    exact Finset.prod_congr (by ext x; simp) fun _ _ => rfl
  rw [hpi_eq]
  refine hswap.trans ?_
  rw [hsingle]
  have hshift : ∀ b : {i : Fin m // ¬i = i₀} → G,
      (PMF.uniformOfFintype G).map (fun g => g + ∑ j, b j) = PMF.uniformOfFintype G := fun b =>
    Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight (∑ j, b j))
  simp_rw [hshift]
  exact PMF.bind_const _ _

/-- Finite keyed XOR combiner of `m` functions `F i : Key i → D → BitString w`
(`main.tex:404-414`). -/
@[nolint defsWithUnderscore]
def xorFinitePRF {m w : ℕ} {Key : Fin m → Type} {D : Type}
    (F : ∀ i : Fin m, Key i → D → BitString w) (keys : ∀ i, Key i) (x : D) : BitString w :=
  ∑ i, F i (keys i) x

/-- Finite PRF reduction from `xorFinitePRF F` to any single component `F i₀`: samples independent
keys for all components, ignores coordinate `i₀`, and XORs the remaining `m - 1` functions with
every reply of its own oracle. -/
@[nolint defsWithUnderscore]
noncomputable def xorFiniteReduction {m w : ℕ} {Key : Fin m → Type} [∀ i, Fintype (Key i)]
    [∀ i, Nonempty (Key i)] {D : Type}
    (F : ∀ i : Fin m, Key i → D → BitString w) (i₀ : Fin m)
    (A : PRF.Adversary D (BitString w)) : ProbOracleComp (fun _ : D => BitString w) Bool := do
  let keys ← ProbOracleComp.sample (ProbComp.uniform (∀ i, Key i))
  ProbOracleComp.simulate
    (fun x => (· + ∑ i ∈ Finset.univ.erase i₀, F i (keys i) x) <$> ProbOracleComp.query x) A

/-- **Finite PRF XOR Security Amplification** (`main.tex:412-414`): for every adversary `A` and
every index `i₀ : Fin m`, the PRF distinguishing advantage of `A` against `xorFinitePRF F` equals
the PRF distinguishing advantage of `xorFiniteReduction F i₀ A` against component `F i₀`. -/
theorem prf_advantage_xorFinitePRF_eq {m w : ℕ} {Key : Fin m → Type}
    [∀ i, Fintype (Key i)] [∀ i, Nonempty (Key i)] {D : Type} [Fintype D] [DecidableEq D]
    (F : ∀ i : Fin m, Key i → D → BitString w) (i₀ : Fin m)
    (A : PRF.Adversary D (BitString w)) :
    PRF.advantage (xorFinitePRF F) A =
      PRF.advantage (F i₀) (xorFiniteReduction F i₀ A) := by
  classical
  have hreal : ProbComp.eval (PRF.realExperiment (xorFinitePRF F) A) =
      ProbComp.eval (PRF.realExperiment (F i₀) (xorFiniteReduction F i₀ A)) := by
    simp only [PRF.realExperiment, xorFiniteReduction, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_simulate, ProbOracleComp.run_map,
      ProbOracleComp.run_query, map_pure, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hupd : (PMF.uniformOfFintype (∀ i, Key i)).bind (fun keys =>
        ProbComp.eval (A.run fun x => pure (xorFinitePRF F keys x))) =
        (PMF.uniformOfFintype (Key i₀)).bind fun k₀ =>
          (PMF.uniformOfFintype (∀ i, Key i)).bind fun keys =>
            ProbComp.eval (A.run fun x =>
              pure (xorFinitePRF F (Function.update keys i₀ k₀) x)) := by
      have hconst : (PMF.uniformOfFintype (Key i₀)).bind (fun k₀ =>
          (PMF.uniformOfFintype (∀ i, Key i)).map (fun keys => Function.update keys i₀ k₀)) =
          PMF.uniformOfFintype (∀ i, Key i) := by
        ext keys'
        rw [PMF.bind_apply, PMF.uniformOfFintype_apply]
        have hinner : ∀ k₀ : Key i₀,
            ((PMF.uniformOfFintype (∀ i, Key i)).map (fun keys => Function.update keys i₀ k₀))
              keys' =
            if k₀ = keys' i₀ then
              (Fintype.card (Key i₀) : ℝ≥0∞) * (Fintype.card (∀ i, Key i) : ℝ≥0∞)⁻¹
            else 0 := by
          intro k₀
          rw [PMF.map_apply]
          by_cases hk : k₀ = keys' i₀
          · subst hk
            simp only [↓reduceIte, PMF.uniformOfFintype_apply]
            have hfib : (Finset.univ.filter fun keys : ∀ i, Key i =>
                keys' = Function.update keys i₀ (keys' i₀)).card = Fintype.card (Key i₀) := by
              let e : Key i₀ ≃ {keys : ∀ i, Key i // keys' = Function.update keys i₀ (keys' i₀)} :=
                { toFun := fun k => ⟨Function.update keys' i₀ k, by
                    funext i
                    by_cases hi : i = i₀ <;> simp [hi]⟩
                  invFun := fun s => s.1 i₀
                  left_inv := fun k => by simp
                  right_inv := fun ⟨s, hs⟩ => by
                    apply Subtype.ext
                    funext i
                    by_cases hi : i = i₀
                    · subst hi; simp
                    · have := congrFun hs i
                      simpa [hi] using this }
              rw [← Fintype.card_subtype]
              exact (Fintype.card_congr e).symm
            rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, hfib, nsmul_eq_mul]
          · simp only [hk, ↓reduceIte]
            rw [tsum_fintype, Finset.sum_eq_zero]
            intro keys _
            have hne : keys' ≠ Function.update keys i₀ k₀ := by
              intro h
              have := congrFun h i₀
              simp at this
              exact hk this.symm
            simp [hne]
        simp_rw [hinner]
        rw [tsum_fintype]
        have hsum : ∑ k₀ : Key i₀,
            PMF.uniformOfFintype (Key i₀) k₀ *
              (if k₀ = keys' i₀ then
                (Fintype.card (Key i₀) : ℝ≥0∞) * (Fintype.card (∀ i, Key i) : ℝ≥0∞)⁻¹
              else 0) =
            PMF.uniformOfFintype (Key i₀) (keys' i₀) *
              ((Fintype.card (Key i₀) : ℝ≥0∞) * (Fintype.card (∀ i, Key i) : ℝ≥0∞)⁻¹) := by
          rw [Finset.sum_eq_single (keys' i₀)]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, PMF.uniformOfFintype_apply, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), one_mul]
      calc (PMF.uniformOfFintype (∀ i, Key i)).bind (fun keys =>
              ProbComp.eval (A.run fun x => pure (xorFinitePRF F keys x)))
          = ((PMF.uniformOfFintype (Key i₀)).bind fun k₀ =>
              (PMF.uniformOfFintype (∀ i, Key i)).map
                (fun keys => Function.update keys i₀ k₀)).bind (fun keys =>
              ProbComp.eval (A.run fun x => pure (xorFinitePRF F keys x))) := by rw [hconst]
        _ = (PMF.uniformOfFintype (Key i₀)).bind fun k₀ =>
              (PMF.uniformOfFintype (∀ i, Key i)).bind fun keys =>
                ProbComp.eval (A.run fun x =>
                  pure (xorFinitePRF F (Function.update keys i₀ k₀) x)) := by
            simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hupd]
    congr 1 with k₀ : 1
    congr 1 with keys : 1
    congr 1
    congr 1
    funext x
    congr 1
    unfold xorFinitePRF
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hideal : ProbComp.eval (PRF.idealExperiment A) =
      ProbComp.eval (PRF.idealExperiment (xorFiniteReduction F i₀ A)) := by
    simp only [PRF.idealExperiment, xorFiniteReduction, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_simulate, ProbOracleComp.run_map,
      ProbOracleComp.run_query, map_pure, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    have hshift : ∀ keys : ∀ i, Key i,
        (PMF.uniformOfFintype (D → BitString w)).bind (fun f =>
          ProbComp.eval (A.run fun x =>
            pure (f x + ∑ i ∈ Finset.univ.erase i₀, F i (keys i) x))) =
        (PMF.uniformOfFintype (D → BitString w)).bind fun f =>
          ProbComp.eval (A.run fun x => pure (f x)) := by
      intro keys
      let g : D → BitString w := fun x => ∑ i ∈ Finset.univ.erase i₀, F i (keys i) x
      exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight g)
        (fun f => ProbComp.eval (A.run fun x => pure (f x)))
    simp_rw [hshift]
    exact (PMF.bind_const _ _).symm
  rw [PRF.advantage, PRF.advantage, hreal, hideal]

/-- Word-level asymptotic real PRF experiment for the `m`-way XOR combiner `xorMultiHash`
(`main.tex:404-414`): samples `m` independent uniform `n`-bit keys (packed into `m * n` bits) and
answers each `inLen n`-bit query with the bitwise XOR of all `m` families. -/
@[nolint defsWithUnderscore]
noncomputable def xorMultiHashRealGame {m : ℕ} (inLen outLen : ℕ → ℕ)
    (families : Fin m → List Bool → List Bool → List Bool)
    (adversary : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let packedKeys ← BitString.sampleList (m * n)
  (adversary n []).run fun request =>
    pure (if request.2.length = inLen n then
      xorMultiHash (outLen n) families
        (fun i : Fin m => BitString.listRow n i.val packedKeys) request.2
    else [])

/-- Per-query handler for `xorMultiHashReduction`: on a valid `inLen n`-bit query `q`, queries
the external oracle, truncates the reply to `outLen n` bits, and XORs it with the outputs of the
other `m - 1` families evaluated under their rows of `otherPacked`. -/
private def xorMultiHashHandler {m : ℕ} (inLen outLen : ℕ → ℕ)
    (families : Fin m → List Bool → List Bool → List Bool) (i₀ : Fin m)
    (n : ℕ) (otherPacked : List Bool) (request : Unit × List Bool) :
    WordOracleComp Unit (List Bool) :=
  if request.2.length = inLen n then
    (fun y => BitString.listXor (outLen n)
      ((List.finRange m).map fun i : Fin m =>
        if i = i₀ then y else families i (BitString.listRow n i.val otherPacked) request.2)) <$>
      (List.take (outLen n) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), request.2))
  else pure []

/-- Word-level oracle-PPT reduction from `xorMultiHashRealGame` to component `i₀ : Fin m`. -/
@[nolint defsWithUnderscore]
noncomputable def xorMultiHashReduction {m : ℕ} (inLen outLen : ℕ → ℕ)
    (families : Fin m → List Bool → List Bool → List Bool) (i₀ : Fin m)
    (adversary : OracleDistinguisher) : OracleDistinguisher :=
  fun n _ => do
    let otherPacked ← ProbOracleComp.sample (BitString.sampleList (m * n))
    ProbOracleComp.simulate (xorMultiHashHandler inLen outLen families i₀ n otherPacked)
      (adversary n [])

private theorem length_le_of_mem_support_xorMultiHashHandler {m : ℕ}
    (inLen outLen : ℕ → ℕ) (families : Fin m → List Bool → List Bool → List Bool)
    (i₀ : Fin m) (n : ℕ) (otherPacked : List Bool) (request : Unit × List Bool)
    {reply : List Bool}
    (hreply : reply ∈ OracleComp.support
      (xorMultiHashHandler inLen outLen families i₀ n otherPacked request)) :
    reply.length ≤ outLen n := by
  unfold xorMultiHashHandler at hreply
  split at hreply
  · obtain ⟨y, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
    simp [BitString.length_listXor]
  · have hEq := OracleComp.eq_of_mem_supportWith_pure hreply
    subst hEq
    simp

private theorem isOraclePPTOn_xorMultiHashHandler {m : ℕ} {inLen outLen : ℕ → ℕ}
    {families : Fin m → List Bool → List Bool → List Bool} (i₀ : Fin m)
    (hfam : ∀ i : Fin m, ComputableInPolyTime (fun p : List Bool × List Bool => families i p.1 p.2)
      (encPair encBits encBits) encBits)
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn
      (encPair (encPair encUnary encBits) (encPair (encFinEnum Unit) encBits)) encBits
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        xorMultiHashHandler inLen outLen families i₀ p.1.1 p.1.2 p.2) := by
  let EIn := encPair (encPair encUnary encBits) (encPair (encFinEnum Unit) encBits)
  let EState := encPair EIn encBits
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Unit × List Bool) => decide (p.2.2.length = inLen p.1.1))
      EIn encBool := by
    have heq : (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        decide (p.2.2.length = inLen p.1.1)) =
        (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
          p.2.2.length == inLen p.1.1) := by
      funext p
      by_cases h : p.2.2.length = inLen p.1.1 <;> simp [h]
    rw [heq]
    have h1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (Unit × List Bool) => p.2.2.length) EIn encUnary := by
      dsimp only [EIn]; fun_prop
    have h2 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × (Unit × List Bool) => inLen p.1.1) EIn encUnary := by
      dsimp only [EIn]
      exact hin.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.unary_beq h1 h2
  have hquery : IsOraclePPTOn EIn encBits
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        List.take (outLen p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.2.2)) :=
    IsOraclePPTOn.query_take ()
      (by dsimp only [EIn]; fun_prop)
      (by dsimp only [EIn]
          exact hout.comp ((ComputableInPolyTime.fst encUnary encBits).comp
            (ComputableInPolyTime.fst _ _)))
  have hcomb : ComputableInPolyTime
      (fun s : ((ℕ × List Bool) × (Unit × List Bool)) × List Bool =>
        BitString.listXor (outLen s.1.1.1)
          ((List.finRange m).map fun i : Fin m =>
            if i = i₀ then s.2
            else families i (BitString.listRow s.1.1.1 i.val s.1.1.2) s.1.2.2))
      EState encBits := by
    have hlist : ComputableInPolyTime
        (fun s : ((ℕ × List Bool) × (Unit × List Bool)) × List Bool =>
          (List.finRange m).map fun i : Fin m =>
            if i = i₀ then s.2
            else families i (BitString.listRow s.1.1.1 i.val s.1.1.2) s.1.2.2)
        EState (encList encBits) := by
      refine ComputableInPolyTime.mapConst (List.finRange m) fun i _ => ?_
      by_cases hi : i = i₀
      · simp only [hi, ↓reduceIte]
        exact ComputableInPolyTime.snd EIn encBits
      · simp only [hi, ↓reduceIte]
        have hrow : ComputableInPolyTime
            (fun s : ((ℕ × List Bool) × (Unit × List Bool)) × List Bool =>
              BitString.listRow s.1.1.1 i.val s.1.1.2) EState encBits := by
          refine ComputableInPolyTime.bitsRowWithInput ?_ (ComputableInPolyTime.const i.val) ?_
          · dsimp only [EState, EIn]; fun_prop
          · dsimp only [EState, EIn]; fun_prop
        have hq : ComputableInPolyTime
            (fun s : ((ℕ × List Bool) × (Unit × List Bool)) × List Bool => s.1.2.2)
            EState encBits := by
          dsimp only [EState, EIn]; fun_prop
        exact (hfam i).comp (hrow.prod hq)
    have hw : ComputableInPolyTime
        (fun s : ((ℕ × List Bool) × (Unit × List Bool)) × List Bool => outLen s.1.1.1)
        EState encUnary := by
      dsimp only [EState, EIn]
      exact hout.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    exact ComputableInPolyTime.bitsXorWithInput hw hlist
  have hthen : IsOraclePPTOn EIn encBits
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        (fun y => BitString.listXor (outLen p.1.1)
          ((List.finRange m).map fun i : Fin m =>
            if i = i₀ then y else families i (BitString.listRow p.1.1 i.val p.1.2) p.2.2)) <$>
          (List.take (outLen p.1.1) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.2.2))) :=
    hquery.map_with (f := fun p y => BitString.listXor (outLen p.1.1)
      ((List.finRange m).map fun i : Fin m =>
        if i = i₀ then y else families i (BitString.listRow p.1.1 i.val p.1.2) p.2.2)) hcomb
  have helse : IsOraclePPTOn (Operation := Unit) EIn encBits
      (fun _ : (ℕ × List Bool) × (Unit × List Bool) => pure ([] : List Bool)) :=
    (ComputableInPolyTime.const (encIn := EIn) (encOut := encBits) ([] : List Bool)).isOraclePPTOn
  have hite := IsOraclePPTOn.ite hcond hthen helse
  simpa only [xorMultiHashHandler, decide_eq_true_eq] using hite

/-- Efficiency of `xorMultiHashReduction`: for every uniform oracle-PPT distinguisher `A`,
`xorMultiHashReduction inLen outLen families i₀ A` is uniform oracle PPT. -/
theorem isOraclePPT_xorMultiHashReduction {m : ℕ} {inLen outLen : ℕ → ℕ}
    {families : Fin m → List Bool → List Bool → List Bool} (i₀ : Fin m)
    {adversary : OracleDistinguisher}
    (hfam : ∀ i : Fin m, ComputableInPolyTime (fun p : List Bool × List Bool => families i p.1 p.2)
      (encPair encBits encBits) encBits)
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (xorMultiHashReduction inLen outLen families i₀ adversary) := by
  have hsample : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList (m * p.1))) := by
    have hmul : ComputableInPolyTime (fun p : ℕ × List Bool => m * p.1)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const m).prod (ComputableInPolyTime.fst encUnary encBits))
    exact (ComputableInPolyTime.sampleList hmul).isOraclePPTOn
  have hsim : IsOraclePPTOn (encPair encUnary encBits) encBool
      (fun caller : ℕ × List Bool =>
        ProbOracleComp.simulate
          (xorMultiHashHandler inLen outLen families i₀ caller.1 caller.2)
          (adversary caller.1 [])) := by
    simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    exact IsOraclePPTOn.interpret_preprocess_open' (operationEncoding := encFinEnum Unit)
      (handler := fun caller : ℕ × List Bool =>
        xorMultiHashHandler inLen outLen families i₀ caller.1 caller.2)
      (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
      (resources := fun caller _ => outLen caller.1)
      hA
      (by fun_prop)
      (isOraclePPTOn_xorMultiHashHandler i₀ hfam hin hout)
      (hout.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst _ _)))
      (fun caller request _ hreply =>
        length_le_of_mem_support_xorMultiHashHandler inLen outLen families i₀
          caller.1 caller.2 request hreply)
  have hsim' : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBool
      (fun p : (ℕ × List Bool) × List Bool =>
        ProbOracleComp.simulate
          (xorMultiHashHandler inLen outLen families i₀ p.1.1 p.2)
          (adversary p.1.1 [])) :=
    hsim.preprocess ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst _ _) |>.prod (ComputableInPolyTime.snd _ _))
  exact hsample.bind_with hsim'

/-- **Theorem (Asymptotic XOR Security Amplification for PRFs, `main.tex:412-414`)**:
given `m` polynomial-time keyed families `families : Fin m → List Bool → List Bool → List Bool`
evaluated on independent uniform `n`-bit keys, if at least one component `families i₀` is a
`PseudorandomFunctionOver inLen outLen`, then the `m`-way XOR combiner `xorMultiHashRealGame`
is computationally indistinguishable from a uniformly random function against all uniform
oracle-PPT distinguishers. -/
theorem xorMultiHash_indistinguishable_prf {m : ℕ} {inLen outLen : ℕ → ℕ}
    {families : Fin m → List Bool → List Bool → List Bool}
    (hfam : ∀ i : Fin m, ComputableInPolyTime (fun p : List Bool × List Bool => families i p.1 p.2)
      (encPair encBits encBits) encBits)
    (hin : ComputableInPolyTime inLen encUnary encUnary)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hsec : ∃ i₀ : Fin m, PseudorandomFunctionOver inLen outLen (families i₀)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (xorMultiHashRealGame inLen outLen families A n))
      (fun A n => ProbComp.eval (prfIdealGame inLen outLen A n))
      (IsOraclePPT encBool) := by
  obtain ⟨i₀, hi₀⟩ := hsec
  intro A hA
  have hred := hi₀.secure (xorMultiHashReduction inLen outLen families i₀ A)
    (isOraclePPT_xorMultiHashReduction i₀ hfam hin hout hA)
  have hreal_eq : ∀ n,
      ProbComp.eval (xorMultiHashRealGame inLen outLen families A n) =
        ProbComp.eval (prfRealGame inLen (families i₀)
          (xorMultiHashReduction inLen outLen families i₀ A) n) := by
    intro n
    simp only [xorMultiHashRealGame, prfRealGame, xorMultiHashReduction,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_simulate,
      ProbComp.eval_bind, BitString.eval_sampleList]
    conv_lhs => rw [← BitString.uniformList_replaceRow n m i₀]
    rw [PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro k₀ hk₀_mem
    have hk₀ : k₀.length = n := BitString.length_of_mem_support_uniformList hk₀_mem
    rw [PMF.bind_map]
    refine congrArg (BitString.uniformList (m * n)).bind (funext fun otherPacked => ?_)
    dsimp only [Function.comp_def]
    congr 1
    congr 1
    funext request
    unfold xorMultiHashHandler
    by_cases hq : request.2.length = inLen n
    · simp only [hq, ↓reduceIte, ProbOracleComp.run_map, ProbOracleComp.run_query,
        map_pure, prfOracle]
      have htake : (families i₀ k₀ request.2).take (outLen n) = families i₀ k₀ request.2 :=
        List.take_of_length_le
          (by rw [hi₀.length_eq k₀ request.2 (by rw [hk₀]; exact hq), hk₀])
      rw [htake]
      congr 1
      have hkeys : ∀ i : Fin m,
          BitString.listRow n i.val (BitString.replaceRow n m i₀.val k₀ otherPacked) =
            Function.update (fun j : Fin m => BitString.listRow n j.val otherPacked) i₀ k₀ i := by
        intro i
        rw [BitString.listRow_replaceRow (width := n) (count := m) (j := i₀.val)
          hk₀ otherPacked i.isLt]
        by_cases hi : i = i₀
        · subst hi; simp
        · have hval : i.val ≠ i₀.val := fun h => hi (Fin.ext h)
          simp [hi, hval]
      rw [xorMultiHash_congr_keys _ _ hkeys, xorMultiHash_update_eq_listXor, List.ofFn_eq_map]
    · simp [hq]
  have hideal_eq : ∀ n,
      ProbComp.eval (prfIdealGame inLen outLen A n) =
        ProbComp.eval (prfIdealGame inLen outLen
          (xorMultiHashReduction inLen outLen families i₀ A) n) := by
    intro n
    simp only [prfIdealGame, xorMultiHashReduction, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbOracleComp.run_simulate,
      ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList]
    rw [PMF.bind_comm]
    have hshift : ∀ otherPacked : List Bool,
        (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind (fun table =>
          ProbComp.eval ((A n []).run fun request =>
            (xorMultiHashHandler inLen outLen families i₀ n otherPacked request).run
              fun req => pure (randomFunctionOracle (inLen n) table req.2))) =
        (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun table =>
          ProbComp.eval ((A n []).run fun request =>
            pure (randomFunctionOracle (inLen n) table request.2)) := by
      intro otherPacked
      let mask : BitString (inLen n) → BitString (outLen n) := fun q =>
        ∑ i ∈ Finset.univ.erase i₀,
          BitString.ofList (outLen n)
            (families i (BitString.listRow n i.val otherPacked) (List.ofFn q))
      have hpoint : ∀ table : BitString (inLen n) → BitString (outLen n),
          (fun request : Unit × List Bool =>
            (xorMultiHashHandler inLen outLen families i₀ n otherPacked request).run
              fun req => pure (randomFunctionOracle (inLen n) table req.2)) =
          (fun request : Unit × List Bool =>
            pure (randomFunctionOracle (inLen n) (table + mask) request.2)) := by
        intro table
        funext ⟨⟨⟩, q⟩
        unfold xorMultiHashHandler
        by_cases hq : q.length = inLen n
        · simp only [hq, ↓reduceIte, ProbOracleComp.run_map, ProbOracleComp.run_query,
            map_pure, randomFunctionOracle]
          congr 1
          have htake : (List.ofFn (table (BitString.ofList (inLen n) q))).take (outLen n) =
              List.ofFn (table (BitString.ofList (inLen n) q)) :=
            List.take_of_length_le (by simp)
          rw [htake, ← List.ofFn_eq_map, BitString.listXor_eq_ofFn_sum]
          congr 1
          rw [Pi.add_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte, BitString.ofList_ofFn]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp only [hne, ↓reduceIte]
          rw [BitString.ofFn_ofList hq]
        · simp [hq, randomFunctionOracle]
      simp_rw [hpoint]
      exact Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight mask)
        (fun table => ProbComp.eval ((A n []).run fun request =>
          pure (randomFunctionOracle (inLen n) table request.2)))
    simp_rw [hshift]
    exact (PMF.bind_const _ _).symm
  simpa only [hreal_eq, hideal_eq] using hred

/-- **Stream-level XOR security amplification (left)** (`main.tex:412-414`, `481-490`):
XORing an ensemble `X` that is computationally indistinguishable from uniform `L n`-bit strings
with any independent PPT-sampleable ensemble `Y` yields an ensemble still computationally
indistinguishable from uniform `L n`-bit strings. -/
theorem stream_xor_indistinguishable_left
    {X Y : ℕ → PMF (List Bool)} {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hX : ComputationallyIndistinguishable X (fun n => BitString.uniformList (L n)))
    (hY : ∃ sampler : ℕ → ProbComp (List Bool),
      IsPPTOn encUnary encBits sampler ∧ ∀ n, ProbComp.eval (sampler n) = Y n) :
    ComputationallyIndistinguishable
      (fun n => (X n).bind fun x => (Y n).map fun y => BitString.listXor (L n) [x, y])
      (fun n => BitString.uniformList (L n)) := by
  obtain ⟨sampler, hsampler, hYeq⟩ := hY
  let process : ℕ → List Bool → ProbComp (List Bool) := fun n x =>
    (fun y => BitString.listXor (L n) [x, y]) <$> sampler n
  have hproc : IsPPT encBits process := by
    have h1 : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool => sampler p.1) :=
      hsampler.preprocess (ComputableInPolyTime.fst encUnary encBits)
    have hxor : ComputableInPolyTime
        (fun s : (ℕ × List Bool) × List Bool => BitString.listXor (L s.1.1) [s.1.2, s.2])
        (encPair (encPair encUnary encBits) encBits) encBits := by
      refine ComputableInPolyTime.bitsXorWithInput
        (hL.comp ((ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)))
        ?_
      have hnil : ComputableInPolyTime
          (fun _ : (ℕ × List Bool) × List Bool => ([] : List (List Bool)))
          (encPair (encPair encUnary encBits) encBits) (encList encBits) :=
        ComputableInPolyTime.const []
      have htail : ComputableInPolyTime
          (fun s : (ℕ × List Bool) × List Bool => [s.2])
          (encPair (encPair encUnary encBits) encBits) (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp ((ComputableInPolyTime.snd _ _).prod hnil)
      exact (ComputableInPolyTime.cons encBits).comp
        (((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)).prod
          htail)
    exact (h1.map_with (f := fun p y => BitString.listXor (L p.1) [p.2, y]) hxor).isPPT
  have hbind := hX.bind hproc
  have hleft : (fun n => (X n).bind fun x => ProbComp.eval (process n x)) =
      (fun n => (X n).bind fun x => (Y n).map fun y => BitString.listXor (L n) [x, y]) := by
    funext n
    congr 1 with x : 1
    simp only [process, ProbComp.eval_map, hYeq n]
  have hright : (fun n => (BitString.uniformList (L n)).bind fun x =>
        ProbComp.eval (process n x)) =
      (fun n => BitString.uniformList (L n)) := by
    funext n
    have hev : ∀ x : List Bool, ProbComp.eval (process n x) =
        (Y n).map fun y => BitString.listXor (L n) [x, y] := fun x => by
      simp only [process, ProbComp.eval_map, hYeq n]
    simp_rw [hev]
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
    have hinv : ∀ y : List Bool,
        (BitString.uniformList (L n)).bind (fun x => PMF.pure (BitString.listXor (L n) [x, y])) =
          BitString.uniformList (L n) := fun y =>
      BitString.uniformList_map_listXor (L n) y
    simp_rw [hinv]
    exact PMF.bind_const _ _
  rwa [hleft, hright] at hbind

/-- **Stream-level XOR security amplification (right)** (`main.tex:412-414`, `481-490`). -/
theorem stream_xor_indistinguishable_right
    {X Y : ℕ → PMF (List Bool)} {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hX : ∃ sampler : ℕ → ProbComp (List Bool),
      IsPPTOn encUnary encBits sampler ∧ ∀ n, ProbComp.eval (sampler n) = X n)
    (hY : ComputationallyIndistinguishable Y (fun n => BitString.uniformList (L n))) :
    ComputationallyIndistinguishable
      (fun n => (X n).bind fun x => (Y n).map fun y => BitString.listXor (L n) [x, y])
      (fun n => BitString.uniformList (L n)) := by
  have hcomm : (fun n => (X n).bind fun x => (Y n).map fun y => BitString.listXor (L n) [x, y]) =
      (fun n => (Y n).bind fun y => (X n).map fun x => BitString.listXor (L n) [y, x]) := by
    funext n
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
    congr 1 with y : 1
    congr 1 with x : 1
    simp only [BitString.listXor_pair_comm]
  rw [hcomm]
  exact stream_xor_indistinguishable_left hL hY hX

private theorem listXor4_eq (w : ℕ) (a b c d : List Bool) :
    BitString.listXor w [BitString.listXor w [BitString.listXor w [a, b], c], d] =
      List.ofFn (BitString.ofList w a + BitString.ofList w b +
        BitString.ofList w c + BitString.ofList w d) := by
  simp only [BitString.listXor_pair, BitString.ofList_ofFn]

/-- **Compositional security of `UltraSecureLazyDigest`** (`main.tex:481-490`): given four
independent PPT-sampleable streams (representing algorithm diversity, temporal rekeying,
hierarchical derivation, and sponge capacity), their four-way bitwise XOR is computationally
indistinguishable from uniform random as soon as ANY ONE of the four streams is. -/
theorem ultraSecure_indistinguishable_of_any
    {X₁ X₂ X₃ X₄ : ℕ → PMF (List Bool)} {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hS₁ : ∃ s, IsPPTOn encUnary encBits s ∧ ∀ n, ProbComp.eval (s n) = X₁ n)
    (hS₂ : ∃ s, IsPPTOn encUnary encBits s ∧ ∀ n, ProbComp.eval (s n) = X₂ n)
    (hS₃ : ∃ s, IsPPTOn encUnary encBits s ∧ ∀ n, ProbComp.eval (s n) = X₃ n)
    (hS₄ : ∃ s, IsPPTOn encUnary encBits s ∧ ∀ n, ProbComp.eval (s n) = X₄ n)
    (hany : ComputationallyIndistinguishable X₁ (fun n => BitString.uniformList (L n)) ∨
      ComputationallyIndistinguishable X₂ (fun n => BitString.uniformList (L n)) ∨
      ComputationallyIndistinguishable X₃ (fun n => BitString.uniformList (L n)) ∨
      ComputationallyIndistinguishable X₄ (fun n => BitString.uniformList (L n))) :
    ComputationallyIndistinguishable
      (fun n => (X₁ n).bind fun a => (X₂ n).bind fun b => (X₃ n).bind fun c => (X₄ n).map fun d =>
        BitString.listXor (L n) [BitString.listXor (L n) [BitString.listXor (L n) [a, b], c], d])
      (fun n => BitString.uniformList (L n)) := by
  have hchain : ∀ {A B C D : ℕ → PMF (List Bool)},
      ComputationallyIndistinguishable A (fun n => BitString.uniformList (L n)) →
      (∃ s, IsPPTOn encUnary encBits s ∧ ∀ n, ProbComp.eval (s n) = B n) →
      (∃ s, IsPPTOn encUnary encBits s ∧ ∀ n, ProbComp.eval (s n) = C n) →
      (∃ s, IsPPTOn encUnary encBits s ∧ ∀ n, ProbComp.eval (s n) = D n) →
      ComputationallyIndistinguishable
        (fun n => (A n).bind fun a => (B n).bind fun b => (C n).bind fun c => (D n).map fun d =>
          BitString.listXor (L n)
            [BitString.listXor (L n) [BitString.listXor (L n) [a, b], c], d])
        (fun n => BitString.uniformList (L n)) := by
    intro A B C D hA hB hC hD
    have h1 := stream_xor_indistinguishable_left hL hA hB
    have h2 := stream_xor_indistinguishable_left hL h1 hC
    have h3 := stream_xor_indistinguishable_left hL h2 hD
    convert h3 using 1
    funext n
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rcases hany with h₁ | h₂ | h₃ | h₄
  · exact hchain h₁ hS₂ hS₃ hS₄
  · convert hchain h₂ hS₁ hS₃ hS₄ using 1
    funext n
    rw [PMF.bind_comm]
    congr 1 with a : 1
    congr 1 with b : 1
    congr 1 with c : 1
    congr 1 with d : 1
    simp only [listXor4_eq]
    congr 1; abel
  · convert hchain h₃ hS₁ hS₂ hS₄ using 1
    funext n
    simp_rw [PMF.bind_comm (X₂ n) (X₃ n)]
    rw [PMF.bind_comm (X₁ n) (X₃ n)]
    congr 1 with a : 1
    congr 1 with b : 1
    congr 1 with c : 1
    congr 1 with d : 1
    simp only [listXor4_eq]
    congr 1; abel
  · convert hchain h₄ hS₁ hS₂ hS₃ using 1
    funext n
    simp only [PMF.map, Function.comp_def]
    simp_rw [PMF.bind_comm (X₃ n) (X₄ n)]
    simp_rw [PMF.bind_comm (X₂ n) (X₄ n)]
    rw [PMF.bind_comm (X₁ n) (X₄ n)]
    congr 1 with a : 1
    congr 1 with b : 1
    congr 1 with c : 1
    congr 1 with d : 1
    simp only [listXor4_eq]
    congr 1
    congr 1
    abel

/-! ### Sections 5 & 7: Rekeying, Hierarchical, and Sponge Pillars (`main.tex:236-297`) -/

/-- **Forward security of deterministic rekeying** (`main.tex:281-294`, `424-436`): when `h` is a
PRF, exposing the derived key `h seed (x n 0)` for a compromised epoch leaves all outputs (or
keys) at `ℓ n` distinct tags `x n 1, ..., x n (ℓ n)` jointly computationally indistinguishable
from an independent uniform key paired with independent uniform outputs. -/
theorem rekeying_forward_security
    {h : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hh : PseudorandomFunctionOver inLen outLen h)
    (x : ∀ n, Fin (ℓ n + 1) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n + 1) => List.ofFn (x n i)) encUnary (encList encBits))
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ComputationallyIndistinguishable
      (generatorEnsemble fun seed =>
        h seed (List.ofFn (x seed.length 0)) ++
          ((List.ofFn fun i : Fin (ℓ seed.length) =>
              List.ofFn (x seed.length i.succ)).map (h seed)).flatten)
      (fun n =>
        (BitString.uniformList (outLen n)).bind fun leakedKey =>
          (BitString.uniformList (ℓ n * outLen n)).map fun earlierOutputs =>
            leakedKey ++ earlierOutputs) := by
  have hmain := lazyDigestBlockPrefix_indistinguishable hh x hx hout
  have hleft : generatorEnsemble (lazyDigestBlockPrefix h (fun n => ℓ n + 1) inLen x) =
      generatorEnsemble (fun seed =>
        h seed (List.ofFn (x seed.length 0)) ++
          ((List.ofFn fun i : Fin (ℓ seed.length) =>
              List.ofFn (x seed.length i.succ)).map (h seed)).flatten) := by
    funext n
    congr 1
    funext seed
    exact lazyDigestBlockPrefix_succ h ℓ inLen x seed
  have hright : (fun n => BitString.uniformList ((ℓ n + 1) * outLen n)) =
      (fun n =>
        (BitString.uniformList (outLen n)).bind fun leakedKey =>
          (BitString.uniformList (ℓ n * outLen n)).map fun earlierOutputs =>
            leakedKey ++ earlierOutputs) := by
    funext n
    rw [show (ℓ n + 1) * outLen n = outLen n + ℓ n * outLen n by ring]
    exact BitString.uniformList_add (outLen n) (ℓ n * outLen n)
  rwa [hleft, hright] at hmain

/-- **Hierarchical domain separation** (`main.tex:236-249`, `438-456`): under injective tag and
position encodings, distinct stream indices `i ≠ j` induce distinct `(epochTag, chunkTag, posTag)`
query triples in `hierarchicalLazyDigest`. -/
theorem hierarchical_domain_separation
    {encTag : String → ℕ → List Bool} {encPos : ℕ → List Bool}
    (htag : ∀ s, Function.Injective (encTag s)) (hpos : Function.Injective encPos) :
    Function.Injective fun i : ℕ =>
      (encTag "epoch" (hierarchicalEpoch i),
       encTag "chunk" (hierarchicalChunk i),
       encPos (hierarchicalPos i)) := by
  intro i j hij
  have he : hierarchicalEpoch i = hierarchicalEpoch j :=
    htag "epoch" (congrArg Prod.fst hij)
  have hc : hierarchicalChunk i = hierarchicalChunk j :=
    htag "chunk" (congrArg (fun p => p.2.1) hij)
  have hp : hierarchicalPos i = hierarchicalPos j :=
    hpos (congrArg (fun p => p.2.2) hij)
  exact hierarchical_index_injective (Prod.ext he (Prod.ext hc hp))

/-- **Sponge XOF prefix consistency** (`main.tex:258-274`): requesting `n` bytes from Keccak's
extended-output function `Keccak.byteXof` and taking the first `m ≤ n` bytes coincides with
requesting `m` bytes directly. -/
theorem sponge_xof_prefix_consistent (layout : Keccak.SpongeLayout) (input : List (Fin 256))
    {m n : ℕ} (hmn : m ≤ n) :
    (Keccak.byteXof layout input n).take m = Keccak.byteXof layout input m := by
  unfold Keccak.byteXof
  exact Keccak.take_byteSponge layout [true, true, true, true] input hmn

/-- **SHAKE256 rate and capacity partition** (`main.tex:267-273`, `458-474`): Keccak's SHAKE256
layout partitions the `1600`-bit permutation state into a `1088`-bit public rate and a `512`-bit
hidden capacity (`256`-bit collision security barrier `2^{c/2} = 2^{256}`). -/
theorem shake256_rate_and_capacity :
    64 * Keccak.shake256Layout.rateLanes = 1088 ∧
    64 * Keccak.shake256Layout.capacityLanes = 512 ∧
    64 * Keccak.shake256Layout.rateLanes + 64 * Keccak.shake256Layout.capacityLanes = 1600 := by
  decide

/-- **Sponge collision / capacity barrier** (`main.tex:267-273`, `458-474`): any collision between
distinct messages under the sponge construction `Cslib.Crypto.Sponge.hash` witnesses either an
output collision, a zero-capacity event, or an inner capacity collision on permutation inputs. -/
theorem sponge_collision_requires_capacity_or_inner_event
    {r c : ℕ} {O : Type*} (hr : 0 < r)
    (P : BitString r × BitString c → BitString r × BitString c)
    (out : BitString r × BitString c → O) (k : ℕ)
    {msg msg' : List Bool} (hne : msg ≠ msg')
    (hcoll : Sponge.hash P out (k + 1) msg = Sponge.hash P out (k + 1) msg') :
    Sponge.ImageCollision P out
        (fun x => Sponge.IsInput P (BitString.toBlocks r (BitString.pad10star r msg)) x ∨
          Sponge.IsInput P (BitString.toBlocks r (BitString.pad10star r msg')) x) ∨
      Sponge.ZeroCapacity P
        (fun x => Sponge.IsInput P (BitString.toBlocks r (BitString.pad10star r msg)) x ∨
          Sponge.IsInput P (BitString.toBlocks r (BitString.pad10star r msg')) x) ∨
      Sponge.ImageCollision P Prod.snd
        (fun x => Sponge.IsInput P (BitString.toBlocks r (BitString.pad10star r msg)) x ∨
          Sponge.IsInput P (BitString.toBlocks r (BitString.pad10star r msg')) x) :=
  Sponge.badEvent_of_hash_eq hr P out k hne hcoll

end Papers.arxiv_2510_12802
