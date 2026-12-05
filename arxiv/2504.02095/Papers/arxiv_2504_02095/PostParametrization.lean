module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Colin Percival, Yan X Zhang,
   "Chunking Attacks on File Backup Services using Content-Defined Chunking", arXiv:2504.02095,
   https://arxiv.org/abs/2504.02095. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02095.Defs
public import Papers.arxiv_2504_02095.Tarsnap
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.MarkovChain.HittingTime
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Parameterization Chunking Attacks (§4)

This module formalizes Section 4 of *Chunking Attacks on File Backup Services using Content-Defined
Chunking* by Boris Alexeev, Colin Percival, and Yan X Zhang (`arXiv:2504.02095`):

1. **Known Chunked Attack (§4.1, `main.tex:466-559`)**:
   - Single Known File detection (`Example \ref{ex:unchunked}`, `main.tex:470-473`).
   - Information-theoretic leakage via `Cslib.Probability.PMF.entropy`, `conditionalEntropy`, and
     `mutualInfo` (`main.tex:475`): for any deterministic observation `obs` (such as compressed
     chunk lengths), `I(obs(X); X) = H(obs(X))`, `H(X | obs(X)) = H(X) - H(obs(X))`, injective
     observations leak `H(X)` with zero residual entropy, and singleton fibers uniquely identify
     the secret (`PMF.pure`).
   - Bounded geometric chunk-size distribution (`main.tex:481`, Fig. 2), leakage-rate calculations
     for Tarsnap, Borg, and Restic, the 128-bit UUID threshold (`main.tex:494`), and the Music
     library two-chunk capacity calculation (`Example \ref{ex:music}`, `main.tex:497-502`).
   - DNA / 23andMe case study (`Example \ref{ex:DNA}`, `Table \ref{tab:distribution_lengths}`,
     `main.tex:506-556`): exact 1-bit leakage out of 2 bits for the single-SNP model, complete
     identification on `{A, C}`, exact `10`-bit 5-SNP uniform entropy, unique identification at
     compressed length `19422`, and rigorous bounds `2.56 < H < 2.62` confirming `≈ 2.6` bits.

2. **Partially Chosen Chunked Attack (§4.2, Attack 7 `\label{attack:partially-chosen-attack}`,
   `main.tex:561-606`)**:
   - Operational trace `Attack7Trace` over `cdcChunk` and distinguishing soundness theorem proving
     strict injectivity of first chunk lengths across all candidates `c ∈ C`.
   - Exact Markov chain expected suffix length `(|C| - 1) · |R| / (|B| · |R_C|)` proved via
     `Cslib.Probability.MarkovChain.hittingTime`, exact `|B|`-fold speedup over passive chunking,
     and the Citizenship example (`2¹³` bytes for Borg/Restic; `2⁶` bytes for Tarsnap near
     `tarsnapMaxChunkSize = 261120`).

## Main definitions

- `Papers.arxiv_2504_02095.truncatedGeomPMF`: Bounded geometric chunk-size PMF on `Fin (M + 1)`.
- `Papers.arxiv_2504_02095.DNABase`, `Papers.arxiv_2504_02095.dnaSingleSNPLength`,
  `Papers.arxiv_2504_02095.dnaTableLengths`, `Papers.arxiv_2504_02095.dnaTableCounts`,
  `Papers.arxiv_2504_02095.dnaTablePMF`: Formal models of Example `ex:DNA` and Table 1.
- `Papers.arxiv_2504_02095.Attack7Trace`: Operational semantics of Attack 7 on `cdcChunk`.
- `Papers.arxiv_2504_02095.eliminationChain`: Absorbing Markov chain modeling Attack 7
  candidate elimination (`main.tex:597-598`).

## Main results

- `Papers.arxiv_2504_02095.known_file_detection_under_encryption`: Example `ex:unchunked`.
- `Papers.arxiv_2504_02095.mutualInfo_deterministic_obs`,
  `Papers.arxiv_2504_02095.conditionalEntropy_deterministic_obs`,
  `Papers.arxiv_2504_02095.conditionalSnd_eq_pure_of_unique_preimage`: Information leakage
  identities (`main.tex:475,542`).
- `Papers.arxiv_2504_02095.dna_single_snp_leaked_bits` and
  `Papers.arxiv_2504_02095.dnaTablePMF_entropy_bounds`: Exact and bounded entropy analyses of
  Example `ex:DNA` (`main.tex:541-555`).
- `Papers.arxiv_2504_02095.attack7_first_chunk_lengths_injective`: Distinguishing soundness of
  Attack 7 (`main.tex:572-598`).
- `Papers.arxiv_2504_02095.hittingTime_eliminationChain` and
  `Papers.arxiv_2504_02095.attack7_expected_suffix_length`: Exact Markov chain hitting-time
  formula (`main.tex:597-598`), speedup (`main.tex:600`), and Citizenship instantiations
  (`main.tex:602-606`).
-/

public section

namespace Papers.arxiv_2504_02095

open scoped ENNReal
open Cslib.Probability Cslib.Probability.PMF

/-! ### Section 1: Information-Theoretic Leakage & Known Chunked Attack (§4.1) -/

/-- Example `ex:unchunked` (Single Known File, `main.tex:470-473`): encrypting each compressed
chunk with a length-preserving cipher preserves the observed chunk-length sequence, so if a known
target file `target` has a distinct compressed chunk-length signature from every other file in a
candidate library `lib`, observing encrypted wire lengths uniquely identifies `target`. -/
theorem known_file_detection_under_encryption {B : Type*} (scheme : ChunkingScheme B)
    (comp enc : List B → List B) (henc : ∀ c, (enc c).length = c.length)
    (lib : Set (List B)) (target : List B)
    (hdist : ∀ f ∈ lib, f ≠ target →
      observedLengths scheme comp f ≠ observedLengths scheme comp target) :
    ∀ f ∈ lib,
      observedLengths scheme (enc ∘ comp) f = observedLengths scheme comp target → f = target := by
  intro f hf hobs
  rw [observedLengths_comp_encrypt scheme comp enc henc f] at hobs
  by_contra hne
  exact hdist f hf hne hobs

/-- For any finite prior `p : PMF α` and deterministic observation `obs : α → β` (such as
compressed chunk lengths), the mutual information between the observation and the secret equals
the Shannon entropy of the observed distribution (`main.tex:475`). -/
theorem mutualInfo_deterministic_obs {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (obs : α → β) :
    mutualInfo (p.map fun x ↦ (obs x, x)) = entropy (p.map obs) := by
  rw [mutualInfo_map]
  have hprod : entropy (p.map fun x ↦ (obs x, x)) = entropy p :=
    entropy_map_of_injective p (fun _ _ h ↦ congrArg Prod.snd h)
  have hid : p.map (fun x ↦ x) = p := PMF.map_id p
  rw [hprod, hid]
  ring

/-- For a deterministic observation `obs`, the remaining conditional entropy of the secret given
the observation equals `H(X) - H(obs(X))` (`main.tex:475`). -/
theorem conditionalEntropy_deterministic_obs {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (obs : α → β) :
    conditionalEntropy (p.map fun x ↦ (obs x, x)) = entropy p - entropy (p.map obs) := by
  have hmi := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (p.map fun x ↦ (obs x, x))
  rw [mutualInfo_deterministic_obs] at hmi
  have hsnd : (p.map fun x ↦ (obs x, x)).map Prod.snd = p := by
    rw [PMF.map_comp]
    exact PMF.map_id p
  rw [hsnd] at hmi
  linarith

/-- If `obs` is injective on `p.support`, then observing `obs(X)` leaks the entire entropy
`H(X)` and reduces the conditional entropy `H(X | obs(X))` to `0` (`main.tex:470-473,541`). -/
theorem conditionalEntropy_eq_zero_of_injOn {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) {obs : α → β} (hinj : Set.InjOn obs p.support) :
    mutualInfo (p.map fun x ↦ (obs x, x)) = entropy p ∧
      conditionalEntropy (p.map fun x ↦ (obs x, x)) = 0 := by
  have hent : entropy (p.map obs) = entropy p := entropy_map_of_injOn p hinj
  rw [mutualInfo_deterministic_obs, conditionalEntropy_deterministic_obs, hent]
  exact ⟨rfl, sub_self _⟩

/-- Singleton-fiber recovery (`main.tex:542`, e.g., DNA length `19422`): if `x₀ ∈ p.support` is
the unique preimage of `y = obs x₀` inside `p.support`, then the posterior distribution given
observation `y` collapses to `PMF.pure x₀` with zero entropy. -/
theorem conditionalSnd_eq_pure_of_unique_preimage {α β : Type*} [Finite α]
    (p : PMF α) (obs : α → β) {x₀ : α} (hx₀ : x₀ ∈ p.support)
    (huniq : ∀ x ∈ p.support, obs x = obs x₀ → x = x₀) :
    conditionalSnd (p.map fun x ↦ (obs x, x)) (obs x₀) = PMF.pure x₀ ∧
      entropy (conditionalSnd (p.map fun x ↦ (obs x, x)) (obs x₀)) = 0 := by
  classical
  have hpx₀ : p x₀ ≠ 0 := (PMF.mem_support_iff p x₀).mp hx₀
  have hmap_eq : (p.map obs) (obs x₀) = p x₀ := by
    rw [PMF.map_apply]
    rw [tsum_eq_single x₀]
    · simp
    · intro x hx
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hne : obs x₀ ≠ obs x := fun heq ↦
          hx (huniq x ((PMF.mem_support_iff p x).mpr hpx) heq.symm)
        simp [hne]
  have hmap_ne : (p.map obs) (obs x₀) ≠ 0 := by rwa [hmap_eq]
  have hpure : conditionalSnd (p.map fun x ↦ (obs x, x)) (obs x₀) = PMF.pure x₀ := by
    ext x
    rw [conditionalSnd_map_prodMk_apply p obs hmap_ne x, hmap_eq, PMF.pure_apply]
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      simp only [↓reduceIte]
      exact ENNReal.div_self hpx₀ (PMF.apply_ne_top p x)
    · simp only [hxx₀, ↓reduceIte]
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hne : obs x ≠ obs x₀ := fun heq ↦
          hxx₀ (huniq x ((PMF.mem_support_iff p x).mpr hpx) heq)
        simp [hne]
  exact ⟨hpure, by rw [hpure, entropy_pure]⟩

/-- Weight function for the bounded (truncated) geometric chunk-size distribution on `Fin (M + 1)`
representing excess chunk length above `L_min` with per-position clash probability `q ≤ 1`
(`main.tex:481`, Figure 2). -/
noncomputable def truncatedGeomWeight (M : ℕ) (q : ℝ≥0∞) (k : Fin (M + 1)) : ℝ≥0∞ :=
  if k.val < M then (1 - q) ^ k.val * q else (1 - q) ^ M

private theorem sum_truncatedGeomWeight (M : ℕ) {q : ℝ≥0∞} (hq : q ≤ 1) :
    ∑ k : Fin (M + 1), truncatedGeomWeight M q k = 1 := by
  induction M with
  | zero =>
    simp [truncatedGeomWeight]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h0 : truncatedGeomWeight (m + 1) q 0 = q := by
      simp [truncatedGeomWeight]
    have htail : ∀ k : Fin (m + 1),
        truncatedGeomWeight (m + 1) q k.succ = (1 - q) * truncatedGeomWeight m q k := by
      intro k
      unfold truncatedGeomWeight
      by_cases hk : k.val < m
      · have hk' : k.val + 1 < m + 1 := by omega
        simp only [Fin.val_succ, hk, hk', ↓reduceIte, pow_succ', mul_assoc]
      · have hk' : ¬ k.val + 1 < m + 1 := by omega
        simp only [Fin.val_succ, hk, hk', ↓reduceIte, pow_succ']
    rw [h0]
    simp_rw [htail, ← Finset.mul_sum, ih, mul_one]
    exact add_tsub_cancel_of_le hq

/-- Bounded geometric chunk-size PMF on `Fin (M + 1)` with per-position clash probability `q ≤ 1`
(`main.tex:481`, Figure 2). -/
noncomputable def truncatedGeomPMF (M : ℕ) (q : ℝ≥0∞) (hq : q ≤ 1) : PMF (Fin (M + 1)) :=
  PMF.ofFintype (truncatedGeomWeight M q) (sum_truncatedGeomWeight M hq)

/-- Real-valued probability mass of the bounded geometric chunk-size distribution on `Fin (M + 1)`.
-/
def truncatedGeomProb (M : ℕ) (q : ℝ) (k : Fin (M + 1)) : ℝ :=
  if k.val < M then (1 - q) ^ k.val * q else (1 - q) ^ M

/-- Exact expected excess length of the bounded geometric chunk-size distribution on `Fin (M + 1)`
(`main.tex:481`):
1. `𝔼[K] = ∑_{j=0}^{M-1} (1 - q)^{j+1}`,
2. `q · 𝔼[K] = (1 - q) · (1 - (1 - q)^M)`. -/
theorem truncatedGeom_expected_excess (M : ℕ) (q : ℝ) :
    (∑ k : Fin (M + 1), (k.val : ℝ) * truncatedGeomProb M q k) =
      ∑ j ∈ Finset.range M, (1 - q) ^ (j + 1) ∧
    q * (∑ k : Fin (M + 1), (k.val : ℝ) * truncatedGeomProb M q k) =
      (1 - q) * (1 - (1 - q) ^ M) := by
  have hsum : ∀ n : ℕ, (∑ k : Fin (n + 1), (k.val : ℝ) * truncatedGeomProb n q k) =
      ∑ j ∈ Finset.range n, (1 - q) ^ (j + 1) := by
    intro n
    induction n with
    | zero =>
      simp [truncatedGeomProb]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, Finset.sum_range_succ, ← ih]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hcast : ∀ k : Fin m,
          truncatedGeomProb (m + 1) q k.castSucc.castSucc =
            truncatedGeomProb m q k.castSucc := by
        intro k
        unfold truncatedGeomProb
        have hlt1 : k.val < m + 1 := by omega
        have hlt2 : k.val < m := k.isLt
        simp [hlt1, hlt2]
      have hlast_m : truncatedGeomProb m q (Fin.last m) = (1 - q) ^ m := by
        simp [truncatedGeomProb]
      have hpenult : truncatedGeomProb (m + 1) q (Fin.last m).castSucc = (1 - q) ^ m * q := by
        simp [truncatedGeomProb]
      have hlast_succ : truncatedGeomProb (m + 1) q (Fin.last (m + 1)) = (1 - q) ^ (m + 1) := by
        simp [truncatedGeomProb]
      have hsplit : (∑ i : Fin (m + 1), (i.castSucc.val : ℝ) *
          truncatedGeomProb (m + 1) q i.castSucc) =
          (∑ k : Fin m, (k.val : ℝ) * truncatedGeomProb m q k.castSucc) +
            (m : ℝ) * ((1 - q) ^ m * q) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcast k]
          simp
        · rw [hpenult]
          simp
      rw [hsplit, hlast_succ, hlast_m]
      simp only [Fin.val_last, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
  refine ⟨hsum M, ?_⟩
  rw [hsum M]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Exact numerical identities for the §4.1 leakage rates, UUID threshold, and Music example
(`main.tex:480, 481, 494, 501`):
1. Tarsnap: `(16 bits) / (2¹⁶ bytes · 8 bits/byte) = 2⁻¹⁵ = 1 / 32768`;
2. Borg & Restic: `(21 bits) / (2²¹ bytes) > 1 / 100000` (bits per byte) and
   `(21 bits) / (2²¹ bytes · 8 bits/byte) = 21 / 2²⁴` (dimensionless bits per bit);
3. UUID threshold: `1.6 × 10⁶ bytes` at rate `1 / 100000` leaks `16 bytes = 128 bits`;
4. Music example (`ex:music`): two 16-bit chunk lengths yield `2^(2 · 16) = 4294967296 > 4 × 10⁹`.
-/
theorem leakage_rate_and_music_identities :
    (16 : ℝ) / ((2 : ℝ) ^ 16 * 8) = (2 : ℝ) ^ (-15 : ℤ) ∧
    (1 : ℝ) / 100000 < (21 : ℝ) / (2 : ℝ) ^ 21 ∧
    (21 : ℝ) / ((2 : ℝ) ^ 21 * 8) = 21 / (2 : ℝ) ^ 24 ∧
    (1600000 : ℝ) * (1 / 100000) * 8 = 128 ∧
    4 * 10 ^ 9 < 2 ^ (2 * 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Section 2: DNA / 23andMe Case Study (Example `ex:DNA`, Table 1, `main.tex:506-556`) -/

/-- The 4-letter DNA nucleotide alphabet `{A, C, T, G}` (`m = 4`, `main.tex:533,541`). -/
inductive DNABase : Type
  | A
  | C
  | T
  | G
  deriving DecidableEq, Repr

/-- Canonical equivalence `DNABase ≃ Fin 4`. -/
def dnaBaseEquivFin4 : DNABase ≃ Fin 4 where
  toFun
    | .A => 0
    | .C => 1
    | .T => 2
    | .G => 3
  invFun i :=
    match i.val with
    | 0 => .A
    | 1 => .C
    | 2 => .T
    | _ => .G
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `DNABase` via `dnaBaseEquivFin4`. -/
instance instFintypeDNABase : Fintype DNABase :=
  Fintype.ofEquiv (Fin 4) dnaBaseEquivFin4.symm

/-- `Nonempty` instance on `DNABase`. -/
instance instNonemptyDNABase : Nonempty DNABase := ⟨.A⟩

/-- `DNABase` has cardinality `4`. -/
theorem card_dnaBase : Fintype.card DNABase = 4 := by
  rw [Fintype.card_congr dnaBaseEquivFin4, Fintype.card_fin]

/-- Single-SNP compressed chunk length mapping from Example `ex:DNA` item 1 (`main.tex:541`):
`A ↦ 7051, C ↦ 7050, T ↦ 7051, G ↦ 7050`, valued in the finite range `{7050, 7051}`. -/
def dnaSingleSNPLength : DNABase → { n : ℕ // n ∈ Finset.Icc 7050 7051 }
  | .A => ⟨7051, by decide⟩
  | .C => ⟨7050, by decide⟩
  | .T => ⟨7051, by decide⟩
  | .G => ⟨7050, by decide⟩

/-- A uniformly random DNA base has exact Shannon entropy `2` bits (`main.tex:541`). -/
theorem dna_single_snp_total_entropy :
    entropy (PMF.uniformOfFintype DNABase) = 2 := by
  rw [entropy_uniform, card_dnaBase]
  have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Example `ex:DNA` item 1 (`main.tex:541`): under a uniform prior on `{A, C, T, G}`, observing
`dnaSingleSNPLength` (`A, T ↦ 7051`; `C, G ↦ 7050`) leaks exactly `1` bit of mutual information,
leaving `1` bit of conditional entropy (exactly half of the `2` bits per base). -/
theorem dna_single_snp_leaked_bits :
    mutualInfo ((PMF.uniformOfFintype DNABase).map fun b ↦ (dnaSingleSNPLength b, b)) = 1 ∧
      conditionalEntropy
        ((PMF.uniformOfFintype DNABase).map fun b ↦ (dnaSingleSNPLength b, b)) = 1 := by
  let f : DNABase → Bool := fun
    | .A => true
    | .C => false
    | .T => true
    | .G => false
  let emb : Bool → { n : ℕ // n ∈ Finset.Icc 7050 7051 } := fun b ↦
    if b then ⟨7051, by decide⟩ else ⟨7050, by decide⟩
  have hemb : Function.Injective emb := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> simp [emb] at h ⊢
  have hcomp : ∀ b : DNABase, dnaSingleSNPLength b = emb (f b) := by
    intro b; cases b <;> rfl
  have hf_unif : (PMF.uniformOfFintype DNABase).map f = PMF.uniformOfFintype Bool := by
    ext y
    rw [uniformOfFintype_map_apply, PMF.uniformOfFintype_apply, card_dnaBase, Fintype.card_bool]
    have hcard : Nat.card { b : DNABase // f b = y } = 2 := by
      cases y
      · let e : { b : DNABase // f b = false } ≃ Fin 2 :=
          { toFun := fun ⟨b, hb⟩ ↦
              match b, hb with
              | .C, _ => 0
              | .G, _ => 1
            invFun := fun i ↦
              match i.val with
              | 0 => ⟨.C, rfl⟩
              | _ => ⟨.G, rfl⟩
            left_inv := fun ⟨b, hb⟩ ↦ by cases b <;> simp [f] at hb ⊢
            right_inv := fun i ↦ by fin_cases i <;> rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
      · let e : { b : DNABase // f b = true } ≃ Fin 2 :=
          { toFun := fun ⟨b, hb⟩ ↦
              match b, hb with
              | .A, _ => 0
              | .T, _ => 1
            invFun := fun i ↦
              match i.val with
              | 0 => ⟨.A, rfl⟩
              | _ => ⟨.T, rfl⟩
            left_inv := fun ⟨b, hb⟩ ↦ by cases b <;> simp [f] at hb ⊢
            right_inv := fun i ↦ by fin_cases i <;> rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hcard, Nat.cast_ofNat, Nat.cast_ofNat]
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hent_obs : entropy ((PMF.uniformOfFintype DNABase).map dnaSingleSNPLength) = 1 := by
    have hEq : (PMF.uniformOfFintype DNABase).map dnaSingleSNPLength =
        ((PMF.uniformOfFintype DNABase).map f).map emb := by
      rw [PMF.map_comp]
      congr 1
      funext b
      exact hcomp b
    rw [hEq, entropy_map_of_injective _ hemb, hf_unif, entropy_uniform, Fintype.card_bool]
    simp
  rw [mutualInfo_deterministic_obs, conditionalEntropy_deterministic_obs, hent_obs,
    dna_single_snp_total_entropy]
  exact ⟨rfl, by norm_num⟩

/-- Example `ex:DNA` item 1 (`main.tex:541`): if the prior is supported only on `{A, C}`, then
`dnaSingleSNPLength` completely determines the SNP (conditional entropy `0`, mutual information
equals the full `1` bit of prior entropy). -/
theorem dna_single_snp_AC_unique :
    let priorAC : PMF DNABase :=
      (PMF.uniformOfFintype Bool).map fun b ↦ if b then DNABase.A else DNABase.C
    mutualInfo (priorAC.map fun b ↦ (dnaSingleSNPLength b, b)) = 1 ∧
      conditionalEntropy (priorAC.map fun b ↦ (dnaSingleSNPLength b, b)) = 0 := by
  intro priorAC
  have hinj_AC : Function.Injective (fun b : Bool ↦ if b then DNABase.A else DNABase.C) := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> simp at h ⊢
  have hsup : Set.InjOn dnaSingleSNPLength priorAC.support := by
    intro x hx y hy hxy
    rw [PMF.mem_support_map_iff] at hx hy
    rcases hx with ⟨bx, _, rfl⟩
    rcases hy with ⟨by', _, rfl⟩
    cases bx <;> cases by' <;> simp [dnaSingleSNPLength] at hxy ⊢
  obtain ⟨hmi, hce⟩ := conditionalEntropy_eq_zero_of_injOn priorAC hsup
  have hent : entropy priorAC = 1 := by
    rw [entropy_map_of_injective _ hinj_AC, entropy_uniform, Fintype.card_bool]
    simp
  rw [hent] at hmi
  exact ⟨hmi, hce⟩

/-- The `9` compressed chunk lengths in Table `tab:distribution_lengths` (`main.tex:550`). -/
def dnaTableLengths (i : Fin 9) : ℕ :=
  19414 + i.val

/-- The `9` exact 5-tuple counts in Table `tab:distribution_lengths` (`main.tex:551`):
`[16, 182, 336, 192, 53, 101, 108, 35, 1]`. -/
def dnaTableCounts (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 16
  | 1 => 182
  | 2 => 336
  | 3 => 192
  | 4 => 53
  | 5 => 101
  | 6 => 108
  | 7 => 35
  | _ => 1

/-- The `9` counts in Table `tab:distribution_lengths` sum to `1024 = 4⁵` (`main.tex:542,551`). -/
theorem dnaTableCounts_sum : ∑ i : Fin 9, dnaTableCounts i = 1024 := by
  decide

/-- The `5`-tuple DNA space `Fin 5 → DNABase` has cardinality `1024` and uniform entropy `10`
bits (`main.tex:542`). -/
theorem dna_five_snp_total_entropy :
    Fintype.card (Fin 5 → DNABase) = 1024 ∧
      entropy (PMF.uniformOfFintype (Fin 5 → DNABase)) = 10 := by
  have hcard : Fintype.card (Fin 5 → DNABase) = 1024 := by
    rw [Fintype.card_fun, card_dnaBase, Fintype.card_fin]
    norm_num
  refine ⟨hcard, ?_⟩
  rw [entropy_uniform, hcard]
  have h1024 : ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
  rw [h1024, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- The empirical compressed-length PMF of Table `tab:distribution_lengths` (`main.tex:550-551`).
-/
noncomputable def dnaTablePMF : PMF (Fin 9) :=
  PMF.ofFintype (fun i : Fin 9 ↦ (dnaTableCounts i : ℝ≥0∞) / 1024) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsum : (∑ i : Fin 9, (dnaTableCounts i : ℝ≥0∞)) = 1024 := by
      exact_mod_cast dnaTableCounts_sum
    rw [hsum]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private theorem logb_two_bounds {c d lo hi : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hlo : 2 ^ lo ≤ c ^ d) (hhi : c ^ d ≤ 2 ^ hi) :
    (lo : ℝ) / d ≤ Real.logb 2 c ∧ Real.logb 2 c ≤ (hi : ℝ) / d := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hloR : (2 : ℝ) ^ lo ≤ (c : ℝ) ^ d := by exact_mod_cast hlo
  have hhiR : (c : ℝ) ^ d ≤ (2 : ℝ) ^ hi := by exact_mod_cast hhi
  have h1 : Real.log ((2 : ℝ) ^ lo) ≤ Real.log ((c : ℝ) ^ d) :=
    Real.log_le_log (by positivity) hloR
  have h2 : Real.log ((c : ℝ) ^ d) ≤ Real.log ((2 : ℝ) ^ hi) :=
    Real.log_le_log (by positivity) hhiR
  rw [Real.log_pow, Real.log_pow] at h1 h2
  constructor
  · rw [div_le_iff₀ hd_pos, Real.logb, mul_comm, ← mul_div_assoc, le_div_iff₀ hlog2_pos]
    linarith
  · rw [le_div_iff₀ hd_pos, Real.logb, div_mul_eq_mul_div, div_le_iff₀ hlog2_pos]
    linarith

/-- Rigorous Shannon entropy bounds for Table `tab:distribution_lengths` (`main.tex:542,550-551`):
`2.56 < entropy dnaTablePMF < 2.62` (confirming `≈ 2.6` bits out of `10` bits). -/
theorem dnaTablePMF_entropy_bounds :
    (2.56 : ℝ) < entropy dnaTablePMF ∧ entropy dnaTablePMF < (2.62 : ℝ) := by
  have hsum_eq : entropy dnaTablePMF =
      10 - (∑ i : Fin 9, (dnaTableCounts i : ℝ) * Real.logb 2 (dnaTableCounts i)) / 1024 := by
    rw [entropy_eq_sum_surprisal]
    have hterm : ∀ i : Fin 9,
        (dnaTablePMF i).toReal * surprisal dnaTablePMF i =
          (dnaTableCounts i : ℝ) / 1024 * (10 - Real.logb 2 (dnaTableCounts i)) := by
      intro i
      have hp : (dnaTablePMF i).toReal = (dnaTableCounts i : ℝ) / 1024 := by
        simp [dnaTablePMF, ENNReal.toReal_div]
      have hpos : (0 : ℝ) < (dnaTableCounts i : ℝ) := by
        fin_cases i <;> norm_num [dnaTableCounts]
      rw [surprisal, hp]
      have hlog : Real.logb 2 ((dnaTableCounts i : ℝ) / 1024) =
          Real.logb 2 (dnaTableCounts i) - 10 := by
        rw [Real.logb_div (ne_of_gt hpos) (by norm_num)]
        have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
        rw [h1024, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        norm_num
      rw [hlog]
      ring
    simp_rw [hterm]
    have hfin : (∑ i : Fin 9, (dnaTableCounts i : ℝ) / 1024 *
        (10 - Real.logb 2 (dnaTableCounts i))) =
        10 * ((∑ i : Fin 9, (dnaTableCounts i : ℝ)) / 1024) -
          (∑ i : Fin 9, (dnaTableCounts i : ℝ) * Real.logb 2 (dnaTableCounts i)) / 1024 := by
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfin]
    have htot : (∑ i : Fin 9, (dnaTableCounts i : ℝ)) = 1024 := by
      exact_mod_cast dnaTableCounts_sum
    rw [htot]
    norm_num
  have hb0 := logb_two_bounds (c := 16) (d := 20) (lo := 80) (hi := 80)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hb1 := logb_two_bounds (c := 182) (d := 20) (lo := 150) (hi := 151)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hb2 := logb_two_bounds (c := 336) (d := 20) (lo := 167) (hi := 168)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hb3 := logb_two_bounds (c := 192) (d := 20) (lo := 151) (hi := 152)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hb4 := logb_two_bounds (c := 53) (d := 20) (lo := 114) (hi := 115)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hb5 := logb_two_bounds (c := 101) (d := 20) (lo := 133) (hi := 134)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hb6 := logb_two_bounds (c := 108) (d := 20) (lo := 135) (hi := 136)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hb7 := logb_two_bounds (c := 35) (d := 20) (lo := 102) (hi := 103)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hb8 : Real.logb 2 ((1 : ℕ) : ℝ) = 0 := by simp
  have hexpand : (∑ i : Fin 9, (dnaTableCounts i : ℝ) * Real.logb 2 (dnaTableCounts i)) =
      16 * Real.logb 2 ((16 : ℕ) : ℝ) + 182 * Real.logb 2 ((182 : ℕ) : ℝ) +
      336 * Real.logb 2 ((336 : ℕ) : ℝ) + 192 * Real.logb 2 ((192 : ℕ) : ℝ) +
      53 * Real.logb 2 ((53 : ℕ) : ℝ) + 101 * Real.logb 2 ((101 : ℕ) : ℝ) +
      108 * Real.logb 2 ((108 : ℕ) : ℝ) + 35 * Real.logb 2 ((35 : ℕ) : ℝ) +
      1 * Real.logb 2 ((1 : ℕ) : ℝ) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, dnaTableCounts]
    norm_num
    ring
  rw [hsum_eq, hexpand, hb8]
  norm_num at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  constructor <;> linarith

/-- Cumulative bucket upper bounds for partitioning `Fin 1024` according to `dnaTableCounts`. -/
private def dnaBucket (k : Fin 1024) : Fin 9 :=
  if k.val < 16 then 0
  else if k.val < 198 then 1
  else if k.val < 534 then 2
  else if k.val < 726 then 3
  else if k.val < 779 then 4
  else if k.val < 880 then 5
  else if k.val < 988 then 6
  else if k.val < 1023 then 7
  else 8

private theorem card_fin_filter_Ico {n a b : ℕ} (hbn : b ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ k.val ∧ k.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_Ico.mpr hk
  · intro k₁ _ k₂ _ h
    exact Fin.ext h
  · intro m hm
    rw [Finset.mem_Ico] at hm
    refine ⟨⟨m, by omega⟩, ?_, rfl⟩
    simp [hm.1, hm.2]

private theorem card_dnaBucket_fiber (i : Fin 9) :
    (Finset.univ.filter fun k : Fin 1024 ↦ dnaBucket k = i).card = dnaTableCounts i := by
  have hfilt : ∀ a b : ℕ, b ≤ 1024 →
      (∀ k : Fin 1024, dnaBucket k = i ↔ a ≤ k.val ∧ k.val < b) →
      (Finset.univ.filter fun k : Fin 1024 ↦ dnaBucket k = i).card = b - a := by
    intro a b hbn hiff
    have heq : (Finset.univ.filter fun k : Fin 1024 ↦ dnaBucket k = i) =
        (Finset.univ.filter fun k : Fin 1024 ↦ a ≤ k.val ∧ k.val < b) := by
      ext k
      simp [hiff k]
    rw [heq, card_fin_filter_Ico hbn]
  fin_cases i
  · exact hfilt 0 16 (by omega) fun k ↦ by unfold dnaBucket; split_ifs <;> simp <;> omega
  · exact hfilt 16 198 (by omega) fun k ↦ by unfold dnaBucket; split_ifs <;> simp <;> omega
  · exact hfilt 198 534 (by omega) fun k ↦ by unfold dnaBucket; split_ifs <;> simp <;> omega
  · exact hfilt 534 726 (by omega) fun k ↦ by unfold dnaBucket; split_ifs <;> simp <;> omega
  · exact hfilt 726 779 (by omega) fun k ↦ by unfold dnaBucket; split_ifs <;> simp <;> omega
  · exact hfilt 779 880 (by omega) fun k ↦ by unfold dnaBucket; split_ifs <;> simp <;> omega
  · exact hfilt 880 988 (by omega) fun k ↦ by unfold dnaBucket; split_ifs <;> simp <;> omega
  · exact hfilt 988 1023 (by omega) fun k ↦ by unfold dnaBucket; split_ifs <;> simp <;> omega
  · exact hfilt 1023 1024 (by omega) fun k ↦ by unfold dnaBucket; split_ifs <;> simp <;> omega

/-- Example `ex:DNA` item 2 (`main.tex:542-555`): there exists a deterministic compressed-length
bucket observation `obs : (Fin 5 → DNABase) → Fin 9` (with compressed lengths
`dnaTableLengths (obs x) ∈ {19414, ..., 19422}`) whose pushforward from the uniform `5`-tuple
prior realizes Table `tab:distribution_lengths` (`dnaTablePMF`) exactly, leaks between `2.56` and
`2.62` bits out of `10` bits, and uniquely identifies the full `5`-tuple whenever the observed
length is `dnaTableLengths 8 = 19422` (`conditionalSnd = PMF.pure x₀`, zero posterior entropy). -/
theorem dna_five_snp_table_realization :
    ∃ obs : (Fin 5 → DNABase) → Fin 9,
      (PMF.uniformOfFintype (Fin 5 → DNABase)).map obs = dnaTablePMF ∧
      (2.56 : ℝ) <
        mutualInfo ((PMF.uniformOfFintype (Fin 5 → DNABase)).map fun x ↦ (obs x, x)) ∧
      mutualInfo ((PMF.uniformOfFintype (Fin 5 → DNABase)).map fun x ↦ (obs x, x)) < 2.62 ∧
      ∃ x₀ : Fin 5 → DNABase, dnaTableLengths (obs x₀) = 19422 ∧
        conditionalSnd ((PMF.uniformOfFintype (Fin 5 → DNABase)).map fun x ↦ (obs x, x)) 8 =
          PMF.pure x₀ ∧
        entropy (conditionalSnd
          ((PMF.uniformOfFintype (Fin 5 → DNABase)).map fun x ↦ (obs x, x)) 8) = 0 := by
  let e : (Fin 5 → DNABase) ≃ Fin 1024 :=
    Fintype.equivFinOfCardEq dna_five_snp_total_entropy.1
  let obs : (Fin 5 → DNABase) → Fin 9 := fun x ↦ dnaBucket (e x)
  have hmap_obs : (PMF.uniformOfFintype (Fin 5 → DNABase)).map obs = dnaTablePMF := by
    ext i
    rw [uniformOfFintype_map_apply, dna_five_snp_total_entropy.1]
    have hcard_fiber : Nat.card { x : Fin 5 → DNABase // obs x = i } = dnaTableCounts i := by
      have heq : { x : Fin 5 → DNABase // obs x = i } ≃
          { k : Fin 1024 // dnaBucket k = i } :=
        Equiv.subtypeEquiv e fun _ ↦ Iff.rfl
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact card_dnaBucket_fiber i
    rw [hcard_fiber]
    simp [dnaTablePMF]
  have hmi_eq : mutualInfo ((PMF.uniformOfFintype (Fin 5 → DNABase)).map fun x ↦ (obs x, x)) =
      entropy dnaTablePMF := by
    rw [mutualInfo_deterministic_obs, hmap_obs]
  obtain ⟨hlo, hhi⟩ := dnaTablePMF_entropy_bounds
  refine ⟨obs, hmap_obs, by rwa [hmi_eq], by rwa [hmi_eq], ?_⟩
  let x₀ : Fin 5 → DNABase := e.symm ⟨1023, by omega⟩
  have hx₀_obs : obs x₀ = 8 := by
    simp [obs, x₀, dnaBucket]
  have hx₀_len : dnaTableLengths (obs x₀) = 19422 := by
    rw [hx₀_obs]
    decide
  have huniq : ∀ x ∈ (PMF.uniformOfFintype (Fin 5 → DNABase)).support,
      obs x = obs x₀ → x = x₀ := by
    intro x _ hobs
    rw [hx₀_obs] at hobs
    have hex : (e x).val = 1023 := by
      unfold obs dnaBucket at hobs
      by_contra hne
      have hlt : (e x).val < 1023 := by omega
      split_ifs at hobs <;> simp at hobs
    have he_eq : e x = ⟨1023, by omega⟩ := Fin.ext hex
    exact e.injective (by simp [x₀, he_eq])
  have hx₀_supp : x₀ ∈ (PMF.uniformOfFintype (Fin 5 → DNABase)).support := by
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply, dna_five_snp_total_entropy.1]
    simp
  obtain ⟨hpure, hent0⟩ :=
    conditionalSnd_eq_pure_of_unique_preimage (PMF.uniformOfFintype (Fin 5 → DNABase)) obs
      hx₀_supp huniq
  rw [hx₀_obs] at hpure hent0
  exact ⟨x₀, hx₀_len, hpure, hent0⟩

/-! ### Section 3: Partially Chosen Chunked Attack — Attack 7 (§4.2, `main.tex:561-606`) -/

/-- Operational trace of Attack 7 (`\label{attack:partially-chosen-attack}`, `main.tex:572-598`):
starting from prefix `p`, initial candidate set `C`, and empty suffix `[]`, each step appends one
character `b : B` and either:
- (`elim`): triggers `shouldSplit` for a *unique* remaining candidate `c₀ ∈ rem` (removing `c₀`
  from `rem`, matching `main.tex:589,597`), or
- (`filler`): triggers `shouldSplit` for no remaining candidate in `rem` (`main.tex:590`). -/
inductive Attack7Trace {B : Type*} [DecidableEq B] (shouldSplit : List B → Bool) (p : List B)
    (C : Finset (List B)) : Finset (List B) → List B → Prop
  | refl : Attack7Trace shouldSplit p C C []
  | elim {rem : Finset (List B)} {s : List B} (b : B) (c₀ : List B)
      (htrace : Attack7Trace shouldSplit p C rem s)
      (hc₀ : c₀ ∈ rem)
      (hclash : shouldSplit (p ++ c₀ ++ (s ++ [b])) = true)
      (huniq : ∀ c ∈ rem, c ≠ c₀ → shouldSplit (p ++ c ++ (s ++ [b])) = false) :
      Attack7Trace shouldSplit p C (rem.erase c₀) (s ++ [b])
  | filler {rem : Finset (List B)} {s : List B} (b : B)
      (htrace : Attack7Trace shouldSplit p C rem s)
      (hnoclash : ∀ c ∈ rem, shouldSplit (p ++ c ++ (s ++ [b])) = false) :
      Attack7Trace shouldSplit p C rem (s ++ [b])

private theorem cdcScan_no_split_append {B : Type*} (shouldSplit : List B → Bool) :
    ∀ (s buf rest : List B),
      (∀ k : ℕ, 1 ≤ k → k ≤ s.length → shouldSplit (buf ++ s.take k) = false) →
      cdcScan shouldSplit buf (s ++ rest) = cdcScan shouldSplit (buf ++ s) rest
  | [], buf, rest, _ => by simp
  | b :: s', buf, rest, hno => by
    rw [List.cons_append, cdcScan_cons]
    have h1 : shouldSplit (buf ++ [b]) = false := by
      have := hno 1 (le_refl 1) (by simp)
      simpa using this
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hno' : ∀ k : ℕ, 1 ≤ k → k ≤ s'.length →
        shouldSplit ((buf ++ [b]) ++ s'.take k) = false := by
      intro k hk1 hkle
      have := hno (k + 1) (by omega) (by simp; omega)
      simpa [List.take_succ_cons, List.append_assoc] using this
    rw [cdcScan_no_split_append shouldSplit s' (buf ++ [b]) rest hno']
    simp [List.append_assoc]

private theorem cdcScan_head_length_ge {B : Type*} (shouldSplit : List B → Bool) :
    ∀ (rest buf : List B), rest ≠ [] →
      ∃ ch cs, cdcScan shouldSplit buf rest = ch :: cs ∧ buf.length + 1 ≤ ch.length
  | [], _, hne => (hne rfl).elim
  | b :: rest', buf, _ => by
    rw [cdcScan_cons]
    split_ifs with h
    · exact ⟨buf ++ [b], cdcScan shouldSplit [] rest', rfl, by simp⟩
    · cases rest' with
      | nil =>
        refine ⟨buf ++ [b], [], ?_, by simp⟩
        simp
      | cons b' rest'' =>
        obtain ⟨ch, cs, heq, hlen⟩ :=
          cdcScan_head_length_ge shouldSplit (b' :: rest'') (buf ++ [b]) (List.cons_ne_nil _ _)
        refine ⟨ch, cs, heq, ?_⟩
        simp at hlen
        omega

private theorem attack7Trace_invariants {B : Type*} [DecidableEq B]
    (shouldSplit : List B → Bool) (p : List B) (C : Finset (List B)) :
    ∀ {rem : Finset (List B)} {s : List B},
      Attack7Trace shouldSplit p C rem s →
      rem ⊆ C ∧
      (∀ c ∈ rem, ∀ k : ℕ, 1 ≤ k → k ≤ s.length →
        shouldSplit (p ++ c ++ s.take k) = false) ∧
      (∃ t : List B → ℕ,
        (∀ c ∈ C \ rem, 1 ≤ t c ∧ t c ≤ s.length ∧
          shouldSplit (p ++ c ++ s.take (t c)) = true ∧
          ∀ k : ℕ, 1 ≤ k → k < t c → shouldSplit (p ++ c ++ s.take k) = false) ∧
        Set.InjOn t ↑(C \ rem)) := by
  intro rem s htrace
  induction htrace with
  | refl =>
    refine ⟨Finset.Subset.refl C, ?_, fun _ ↦ 0, ?_, ?_⟩
    · intro c _ k hk1 hkle
      simp at hkle
      omega
    · intro c hc
      simp at hc
    · intro c hc
      simp at hc
  | elim b c₀ hprev hc₀ hclash huniq ih =>
    rename_i rem' s'
    obtain ⟨hsub, hrem_no, t, ht_prop, ht_inj⟩ := ih
    refine ⟨Finset.Subset.trans (Finset.erase_subset c₀ rem') hsub, ?_, ?_⟩
    · intro c hc k hk1 hkle
      have hc' : c ∈ rem' := Finset.mem_of_mem_erase hc
      have hne : c ≠ c₀ := Finset.ne_of_mem_erase hc
      rw [List.length_append, List.length_singleton] at hkle
      by_cases hlt : k ≤ s'.length
      · rw [List.take_append_of_le_length hlt]
        exact hrem_no c hc' k hk1 hlt
      · have hk_eq : k = s'.length + 1 := by omega
        subst hk_eq
        rw [List.take_of_length_le (by simp)]
        exact huniq c hc' hne
    · refine ⟨fun c ↦ if c = c₀ then s'.length + 1 else t c, ?_, ?_⟩
      · intro c hc
        rw [Finset.mem_sdiff, Finset.mem_erase] at hc
        by_cases hcc₀ : c = c₀
        · subst hcc₀
          simp only [↓reduceIte, List.length_append, List.length_singleton]
          refine ⟨by omega, le_refl _, ?_, ?_⟩
          · rw [List.take_of_length_le (by simp)]
            exact hclash
          · intro k hk1 hklt
            have hle : k ≤ s'.length := by omega
            rw [List.take_append_of_le_length hle]
            exact hrem_no c hc₀ k hk1 hle
        · simp only [hcc₀, ↓reduceIte, List.length_append, List.length_singleton]
          have hc_old : c ∈ C \ rem' := Finset.mem_sdiff.mpr ⟨hc.1, fun hm ↦ hc.2 ⟨hcc₀, hm⟩⟩
          obtain ⟨ht1, htle, htsplit, htmin⟩ := ht_prop c hc_old
          refine ⟨ht1, by omega, ?_, ?_⟩
          · rw [List.take_append_of_le_length htle]
            exact htsplit
          · intro k hk1 hklt
            rw [List.take_append_of_le_length (by omega)]
            exact htmin k hk1 hklt
      · intro c₁ hc₁ c₂ hc₂ hteq
        rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_erase] at hc₁ hc₂
        by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀
        · rw [h1, h2]
        · simp only [h1, h2, ↓reduceIte] at hteq
          have hc₂_old : c₂ ∈ C \ rem' :=
            Finset.mem_sdiff.mpr ⟨hc₂.1, fun hm ↦ hc₂.2 ⟨h2, hm⟩⟩
          have htle := (ht_prop c₂ hc₂_old).2.1
          omega
        · simp only [h1, h2, ↓reduceIte] at hteq
          have hc₁_old : c₁ ∈ C \ rem' :=
            Finset.mem_sdiff.mpr ⟨hc₁.1, fun hm ↦ hc₁.2 ⟨h1, hm⟩⟩
          have htle := (ht_prop c₁ hc₁_old).2.1
          omega
        · simp only [h1, h2, ↓reduceIte] at hteq
          have hc₁_old : c₁ ∈ C \ rem' :=
            Finset.mem_sdiff.mpr ⟨hc₁.1, fun hm ↦ hc₁.2 ⟨h1, hm⟩⟩
          have hc₂_old : c₂ ∈ C \ rem' :=
            Finset.mem_sdiff.mpr ⟨hc₂.1, fun hm ↦ hc₂.2 ⟨h2, hm⟩⟩
          exact ht_inj hc₁_old hc₂_old hteq
  | filler b hprev hnoclash ih =>
    rename_i rem' s'
    obtain ⟨hsub, hrem_no, t, ht_prop, ht_inj⟩ := ih
    refine ⟨hsub, ?_, t, ?_, ht_inj⟩
    · intro c hc k hk1 hkle
      rw [List.length_append, List.length_singleton] at hkle
      by_cases hlt : k ≤ s'.length
      · rw [List.take_append_of_le_length hlt]
        exact hrem_no c hc k hk1 hlt
      · have hk_eq : k = s'.length + 1 := by omega
        subst hk_eq
        rw [List.take_of_length_le (by simp)]
        exact hnoclash c hc
    · intro c hc
      obtain ⟨ht1, htle, htsplit, htmin⟩ := ht_prop c hc
      rw [List.length_append, List.length_singleton]
      refine ⟨ht1, by omega, ?_, ?_⟩
      · rw [List.take_append_of_le_length htle]
        exact htsplit
      · intro k hk1 hklt
        rw [List.take_append_of_le_length (by omega)]
        exact htmin k hk1 hklt

/-- Attack 7 Distinguishing Soundness (`\label{attack:partially-chosen-attack}`,
`main.tex:572-598`): suppose all candidates `c ∈ C` have fixed known length `L` and no breakpoint
occurs inside `p ++ c`, and an Attack 7 trace starting from `(C, [])` terminates with at most one
remaining candidate (`rem.card ≤ 1`) and suffix `s`. Then for every nonempty trailing continuation
`tail ≠ []`, the first chunk emitted by `cdcChunk shouldSplit (p ++ c ++ s ++ tail)` has a
strictly distinct length for every candidate `c ∈ C` (uniquely identifying the secret `c`). -/
theorem attack7_first_chunk_lengths_injective {B : Type*} [DecidableEq B]
    (shouldSplit : List B → Bool) (p : List B) (C rem : Finset (List B)) (L : ℕ) (s tail : List B)
    (hlen : ∀ c ∈ C, c.length = L)
    (hno_pc : ∀ c ∈ C, ∀ k : ℕ, 1 ≤ k → k ≤ (p ++ c).length →
      shouldSplit ((p ++ c).take k) = false)
    (htrace : Attack7Trace shouldSplit p C rem s)
    (hstop : rem.card ≤ 1)
    (htail : tail ≠ []) :
    Set.InjOn
      (fun c : List B ↦ (cdcChunk shouldSplit (p ++ c ++ s ++ tail)).head?.map List.length)
      ↑C := by
  obtain ⟨hsub, hrem_no, t, ht_prop, ht_inj⟩ := attack7Trace_invariants shouldSplit p C htrace
  have hfirst_elim : ∀ c ∈ C \ rem,
      (cdcChunk shouldSplit (p ++ c ++ s ++ tail)).head?.map List.length =
        some (p.length + L + t c) := by
    intro c hc
    have hcC : c ∈ C := (Finset.mem_sdiff.mp hc).1
    obtain ⟨ht1, htle, htsplit, htmin⟩ := ht_prop c hc
    have hscan1 : cdcChunk shouldSplit (p ++ c ++ s ++ tail) =
        cdcScan shouldSplit (p ++ c) (s ++ tail) := by
      rw [cdcChunk_eq_cdcScan, List.append_assoc (p ++ c) s tail]
      have := cdcScan_no_split_append shouldSplit (p ++ c) [] (s ++ tail) (by
        intro k hk1 hkle
        simpa using hno_pc c hcC k hk1 hkle)
      simpa using this
    rw [hscan1]
    have hsplit_s : s = s.take (t c - 1) ++ s[t c - 1]'(by omega) :: s.drop (t c) := by
      have h2 : s.drop (t c - 1) = s[t c - 1]'(by omega) :: s.drop (t c) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        congr 2
        omega
      calc s = s.take (t c - 1) ++ s.drop (t c - 1) := (List.take_append_drop _ _).symm
        _ = s.take (t c - 1) ++ s[t c - 1]'(by omega) :: s.drop (t c) := by rw [h2]
    have hscan2 : cdcScan shouldSplit (p ++ c) (s ++ tail) =
        cdcScan shouldSplit (p ++ c ++ s.take (t c - 1))
          (s[t c - 1]'(by omega) :: (s.drop (t c) ++ tail)) := by
      conv_lhs => rw [hsplit_s, List.append_assoc, List.cons_append]
      exact cdcScan_no_split_append shouldSplit (s.take (t c - 1)) (p ++ c) _ (by
        intro k hk1 hkle
        rw [List.length_take] at hkle
        have hlt : k < t c := by omega
        rw [List.take_take, Nat.min_eq_left (by omega)]
        exact htmin k hk1 hlt)
    rw [hscan2, cdcScan_cons]
    have htake_eq : s.take (t c - 1) ++ [s[t c - 1]'(by omega)] = s.take (t c) := by
      have hidx : t c = (t c - 1) + 1 := by omega
      conv_rhs => rw [hidx, List.take_succ_eq_append_getElem (by omega)]
    rw [List.append_assoc (p ++ c), htake_eq, htsplit]
    simp only [↓reduceIte, List.head?_cons, Option.map_some, List.length_append, hlen c hcC,
      List.length_take, Nat.min_eq_left htle]
  have hfirst_rem : ∀ c ∈ rem, ∃ m : ℕ,
      (cdcChunk shouldSplit (p ++ c ++ s ++ tail)).head?.map List.length = some m ∧
      p.length + L + s.length + 1 ≤ m := by
    intro c hc
    have hcC : c ∈ C := hsub hc
    have hscan : cdcChunk shouldSplit (p ++ c ++ s ++ tail) =
        cdcScan shouldSplit (p ++ c ++ s) tail := by
      rw [cdcChunk_eq_cdcScan]
      have hno_all : ∀ k : ℕ, 1 ≤ k → k ≤ (p ++ c ++ s).length →
          shouldSplit ([] ++ (p ++ c ++ s).take k) = false := by
        intro k hk1 hkle
        simp only [List.nil_append]
        by_cases hpc : k ≤ (p ++ c).length
        · rw [List.take_append_of_le_length hpc]
          exact hno_pc c hcC k hk1 hpc
        · rw [List.take_append]
          have h1 : (p ++ c).take k = p ++ c := List.take_of_length_le (by omega)
          rw [h1]
          rw [List.length_append] at hkle
          exact hrem_no c hc (k - (p ++ c).length) (by omega) (by omega)
      simpa using cdcScan_no_split_append shouldSplit (p ++ c ++ s) [] tail hno_all
    rw [hscan]
    obtain ⟨ch, cs, heq, hchlen⟩ := cdcScan_head_length_ge shouldSplit tail (p ++ c ++ s) htail
    refine ⟨ch.length, by rw [heq]; rfl, ?_⟩
    simp only [List.length_append, hlen c hcC] at hchlen
    omega
  intro c₁ hc₁ c₂ hc₂ heq
  rw [Finset.mem_coe] at hc₁ hc₂
  dsimp only at heq
  by_cases h1 : c₁ ∈ rem <;> by_cases h2 : c₂ ∈ rem
  · exact Finset.card_le_one.mp hstop c₁ h1 c₂ h2
  · have hc₂' : c₂ ∈ C \ rem := Finset.mem_sdiff.mpr ⟨hc₂, h2⟩
    obtain ⟨m, hm, hmge⟩ := hfirst_rem c₁ h1
    rw [hm, hfirst_elim c₂ hc₂', Option.some.injEq] at heq
    have htle := (ht_prop c₂ hc₂').2.1
    omega
  · have hc₁' : c₁ ∈ C \ rem := Finset.mem_sdiff.mpr ⟨hc₁, h1⟩
    obtain ⟨m, hm, hmge⟩ := hfirst_rem c₂ h2
    rw [hfirst_elim c₁ hc₁', hm, Option.some.injEq] at heq
    have htle := (ht_prop c₁ hc₁').2.1
    omega
  · have hc₁' : c₁ ∈ C \ rem := Finset.mem_sdiff.mpr ⟨hc₁, h1⟩
    have hc₂' : c₂ ∈ C \ rem := Finset.mem_sdiff.mpr ⟨hc₂, h2⟩
    rw [hfirst_elim c₁ hc₁', hfirst_elim c₂ hc₂', Option.some.injEq] at heq
    exact ht_inj hc₁' hc₂' (by omega)

/-- Absorbing Markov chain on `Fin (m + 1)` modeling Attack 7 candidate elimination
(`main.tex:597-598`): state `0` (1 candidate left) is absorbing, while state `k + 1` eliminates one
candidate and transitions to `k` with probability `p ≤ 1`, or stays at `k + 1` with probability
`1 - p`. -/
noncomputable def eliminationChain (m : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) :
    MarkovChain (Fin (m + 1)) where
  step x :=
    if hx : x = 0 then
      PMF.pure 0
    else
      PMF.ofFintype
        (fun y : Fin (m + 1) ↦
          if y.val + 1 = x.val then p else if y = x then 1 - p else 0)
        (by
          let pred : Fin (m + 1) := ⟨x.val - 1, by omega⟩
          have hpred_ne : pred ≠ x := by
            intro h
            have hval := congrArg Fin.val h
            have hx0 : x.val ≠ 0 := fun hz ↦ hx (Fin.ext hz)
            dsimp [pred] at hval
            omega
          have hpred_succ : pred.val + 1 = x.val := by
            have hx0 : x.val ≠ 0 := fun hz ↦ hx (Fin.ext hz)
            dsimp [pred]
            omega
          rw [Finset.sum_eq_add pred x hpred_ne]
          · have h1 : (if pred.val + 1 = x.val then p else if pred = x then 1 - p else 0) = p := by
              simp [hpred_succ]
            have h2 : (if x.val + 1 = x.val then p else if x = x then 1 - p else 0) = 1 - p := by
              simp
            rw [h1, h2]
            exact add_tsub_cancel_of_le hp
          · intro y _ hy
            have hne_succ : y.val + 1 ≠ x.val := by
              intro heq
              apply hy.1
              exact Fin.ext (by dsimp [pred]; omega)
            simp [hne_succ, hy.2]
          · intro h; exact (h (Finset.mem_univ pred)).elim
          · intro h; exact (h (Finset.mem_univ x)).elim)

/-- Exact Markov chain hitting time of `eliminationChain` (`main.tex:597-598`): for any
step-elimination probability `0 < p ≤ 1` and any starting state `k : Fin (m + 1)`, the expected
number of characters until `0` eliminations remain is exactly `k / p`. -/
theorem hittingTime_eliminationChain (m : ℕ) {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (k : Fin (m + 1)) :
    MarkovChain.hittingTime (eliminationChain m p hp1) 0 k = (k.val : ℝ≥0∞) / p := by
  let P := eliminationChain m p hp1
  have hp_ne0 : p ≠ 0 := ne_of_gt hp0
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hstep_pred : ∀ (x : Fin (m + 1)) (hx : x ≠ 0),
      P x ⟨x.val - 1, by omega⟩ = p := by
    intro x hx
    have hx0 : x.val ≠ 0 := fun hz ↦ hx (Fin.ext hz)
    change (eliminationChain m p hp1).step x ⟨x.val - 1, by omega⟩ = p
    unfold eliminationChain
    simp only [hx, ↓reduceDIte, PMF.ofFintype_apply]
    have hsucc : x.val - 1 + 1 = x.val := by omega
    simp [hsucc]
  have hstep_self : ∀ (x : Fin (m + 1)) (hx : x ≠ 0), P x x = 1 - p := by
    intro x hx
    change (eliminationChain m p hp1).step x x = 1 - p
    unfold eliminationChain
    simp only [hx, ↓reduceDIte, PMF.ofFintype_apply]
    simp
  have hstep_other : ∀ (x y : Fin (m + 1)), x ≠ 0 → y ≠ ⟨x.val - 1, by omega⟩ → y ≠ x →
      P x y = 0 := by
    intro x y hx hy1 hy2
    have hx0 : x.val ≠ 0 := fun hz ↦ hx (Fin.ext hz)
    change (eliminationChain m p hp1).step x y = 0
    unfold eliminationChain
    simp only [hx, ↓reduceDIte, PMF.ofFintype_apply]
    have hne : y.val + 1 ≠ x.val := by
      intro heq
      apply hy1
      exact Fin.ext (by dsimp only; omega)
    simp [hne, hy2]
  have hreach : ∀ x : Fin (m + 1),
      Relation.ReflTransGen (fun a b ↦ P a b ≠ 0) x 0 := by
    intro x
    obtain ⟨n, hn⟩ : ∃ n : ℕ, x.val = n := ⟨x.val, rfl⟩
    induction n generalizing x with
    | zero =>
      have hx0 : x = 0 := Fin.ext hn
      rw [hx0]
    | succ j ih =>
      have hx_ne : x ≠ 0 := fun hz ↦ by
        have hzv : x.val = 0 := congrArg Fin.val hz
        omega
      let pred : Fin (m + 1) := ⟨x.val - 1, by omega⟩
      have h1 : P x pred ≠ 0 := by rw [hstep_pred x hx_ne]; exact hp_ne0
      exact Relation.ReflTransGen.head h1 (ih pred (by dsimp [pred]; omega))
  have hfin : ∀ x : Fin (m + 1), MarkovChain.hittingTime P 0 x ≠ ⊤ := fun x ↦
    MarkovChain.hittingTime_ne_top (P := P) (S := Set.univ) (fun _ _ _ _ ↦ trivial)
      (fun y _ ↦ hreach y) trivial
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k.val = n := ⟨k.val, rfl⟩
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := Fin.ext hn
    rw [hk0]
    simp [MarkovChain.hittingTime_self]
  | succ j ih =>
    have hk_ne : k ≠ 0 := fun hz ↦ by
      have hzv : k.val = 0 := congrArg Fin.val hz
      omega
    let pred : Fin (m + 1) := ⟨k.val - 1, by omega⟩
    have hpred_val : pred.val = j := by dsimp [pred]; omega
    have hpred_ne : pred ≠ k := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [pred] at hval
      omega
    have heq := MarkovChain.hittingTime_eq_of_ne (P := P) hk_ne
    have hsum : (∑ y : Fin (m + 1), P k y * MarkovChain.hittingTime P 0 y) =
        p * MarkovChain.hittingTime P 0 pred + (1 - p) * MarkovChain.hittingTime P 0 k := by
      rw [Finset.sum_eq_add pred k hpred_ne]
      · rw [hstep_pred k hk_ne, hstep_self k hk_ne]
      · intro y _ hy
        rw [hstep_other k y hk_ne hy.1 hy.2, zero_mul]
      · intro h; exact (h (Finset.mem_univ pred)).elim
      · intro h; exact (h (Finset.mem_univ k)).elim
    rw [hsum] at heq
    have hdecomp : MarkovChain.hittingTime P 0 k =
        p * MarkovChain.hittingTime P 0 k + (1 - p) * MarkovChain.hittingTime P 0 k := by
      rw [← add_mul, add_tsub_cancel_of_le hp1, one_mul]
    have htail_top : (1 - p) * MarkovChain.hittingTime P 0 k ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (hfin k)
    have hcancel : p * MarkovChain.hittingTime P 0 k =
        1 + p * MarkovChain.hittingTime P 0 pred := by
      have htmp : p * MarkovChain.hittingTime P 0 k + (1 - p) * MarkovChain.hittingTime P 0 k =
          (1 + p * MarkovChain.hittingTime P 0 pred) +
            (1 - p) * MarkovChain.hittingTime P 0 k := by
        calc p * MarkovChain.hittingTime P 0 k + (1 - p) * MarkovChain.hittingTime P 0 k
            = MarkovChain.hittingTime P 0 k := hdecomp.symm
          _ = 1 + (p * MarkovChain.hittingTime P 0 pred +
                (1 - p) * MarkovChain.hittingTime P 0 k) := heq
          _ = (1 + p * MarkovChain.hittingTime P 0 pred) +
                (1 - p) * MarkovChain.hittingTime P 0 k := (add_assoc _ _ _).symm
      exact (ENNReal.add_left_inj htail_top).mp htmp
    rw [ih pred hpred_val, hpred_val] at hcancel
    have hmul_div : p * ((j : ℝ≥0∞) / p) = (j : ℝ≥0∞) := by
      rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hp_ne0 hp_top, one_mul]
    rw [hmul_div] at hcancel
    have hnum : p * MarkovChain.hittingTime P 0 k = (k.val : ℝ≥0∞) := by
      rw [hcancel, hn, Nat.cast_succ, add_comm]
    calc MarkovChain.hittingTime P 0 k
        = (p * MarkovChain.hittingTime P 0 k) / p := by
          rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel hp_ne0 hp_top, one_mul]
      _ = (k.val : ℝ≥0∞) / p := by rw [hnum]

/-- Attack 7 Expected Suffix Length (`main.tex:597-598`): with alphabet size `|B|`, clash-set
size `|R_C|`, hash range size `|R|`, and `|C| ≥ 1` candidates, the Markov chain expected suffix
length to distinguish all `|C|` choices (eliminating `|C| - 1` of them) is exactly
`(|C| - 1) · |R| / (|B| · |R_C|)`. -/
theorem attack7_expected_suffix_length (C_card B_card Rc_card R_card : ℕ)
    (hB : 0 < B_card) (hRc : 0 < Rc_card) (hle : B_card * Rc_card ≤ R_card) :
    let p : ℝ≥0∞ := ((B_card * Rc_card : ℕ) : ℝ≥0∞) / (R_card : ℝ≥0∞)
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      exact ENNReal.div_le_of_le_mul (by simpa using (Nat.cast_le (α := ℝ≥0∞)).mpr hle)
    MarkovChain.hittingTime (eliminationChain (C_card - 1) p hp1) 0 (Fin.last (C_card - 1)) =
      ((C_card - 1 : ℕ) : ℝ≥0∞) * (R_card : ℝ≥0∞) / ((B_card * Rc_card : ℕ) : ℝ≥0∞) := by
  intro p hp1
  have hRpos : 0 < R_card := lt_of_lt_of_le (Nat.mul_pos hB hRc) hle
  have hBR_ne0 : ((B_card * Rc_card : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hB hRc))
  have hBR_top : ((B_card * Rc_card : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hR_top : (R_card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R_card
  have hp0 : 0 < p := by
    dsimp only [p]
    exact ENNReal.div_pos hBR_ne0 hR_top
  rw [hittingTime_eliminationChain (C_card - 1) hp0 hp1 (Fin.last (C_card - 1))]
  simp only [Fin.val_last, p]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr hBR_top) (Or.inr hBR_ne0), inv_inv]
  ring

/-- Attack 7 `|B|`-Fold Speedup (`main.tex:600`): for a binary choice (`|C| = 2`), passive known
chunking requires expected length `|R| / |R_C|` per clash, which is exactly `|B|` times Attack 7's
expected suffix length `|R| / (|B| · |R_C|)`. -/
theorem attack7_speedup_factor (B_card Rc_card R_card : ℕ)
    (hB : 0 < B_card) (hRc : 0 < Rc_card) (hle : B_card * Rc_card ≤ R_card) :
    let p : ℝ≥0∞ := ((B_card * Rc_card : ℕ) : ℝ≥0∞) / (R_card : ℝ≥0∞)
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      exact ENNReal.div_le_of_le_mul (by simpa using (Nat.cast_le (α := ℝ≥0∞)).mpr hle)
    (B_card : ℝ≥0∞) *
        MarkovChain.hittingTime (eliminationChain 1 p hp1) 0 (Fin.last 1) =
      (R_card : ℝ≥0∞) / (Rc_card : ℝ≥0∞) := by
  intro p hp1
  have hlen := attack7_expected_suffix_length 2 B_card Rc_card R_card hB hRc hle
  simp only [Nat.reduceSub, Nat.cast_one, one_mul] at hlen
  rw [hlen, Nat.cast_mul]
  have hB_ne0 : (B_card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hB_top : (B_card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B_card
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hB_ne0) (Or.inl hB_top)]
  calc (B_card : ℝ≥0∞) * ((B_card : ℝ≥0∞)⁻¹ * (Rc_card : ℝ≥0∞)⁻¹ * (R_card : ℝ≥0∞))
      = ((B_card : ℝ≥0∞) * (B_card : ℝ≥0∞)⁻¹) * ((Rc_card : ℝ≥0∞)⁻¹ * (R_card : ℝ≥0∞)) := by ring
    _ = 1 * ((Rc_card : ℝ≥0∞)⁻¹ * (R_card : ℝ≥0∞)) := by
        rw [ENNReal.mul_inv_cancel hB_ne0 hB_top]
    _ = (Rc_card : ℝ≥0∞)⁻¹ * (R_card : ℝ≥0∞) := one_mul _

/-- Example Citizenship (`main.tex:602-603`): for a binary choice (`|C| = 2`, byte alphabet
`|B| = 2⁸`, Borg/Restic clash probability `1 / 2²¹`), Attack 7 requires an average of
`2²¹ / 2⁸ = 2¹³ = 8192` bytes. -/
theorem citizenship_borg_restic_expected_bytes :
    let p : ℝ≥0∞ := ((2 ^ 8 * 1 : ℕ) : ℝ≥0∞) / ((2 ^ 21 : ℕ) : ℝ≥0∞)
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      exact ENNReal.div_le_of_le_mul (by norm_num)
    MarkovChain.hittingTime (eliminationChain 1 p hp1) 0 (Fin.last 1) = 2 ^ 13 := by
  intro p hp1
  have hlen := attack7_expected_suffix_length 2 (2 ^ 8) 1 (2 ^ 21) (by decide) (by decide)
    (by decide)
  simp only [Nat.reduceSub, Nat.cast_one, one_mul] at hlen
  rw [hlen]
  have h21 : ((2 ^ 21 : ℕ) : ℝ≥0∞) = (2 ^ 8 : ℝ≥0∞) * (2 ^ 13 : ℝ≥0∞) := by norm_num
  have h8 : ((2 ^ 8 * 1 : ℕ) : ℝ≥0∞) = (2 ^ 8 : ℝ≥0∞) := by norm_num
  rw [h21, h8, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Example Citizenship for Tarsnap (`main.tex:605`): near `tarsnapMaxChunkSize = 261120`, the
exact Tarsnap window bound is `tarsnapWindowBound tarsnapMaxChunkSize = 989` (`≈ 2¹⁰`).
1. With the paper's `2¹⁰`-window approximation and `|R| = 2²⁴`, Attack 7 averages `2⁶ = 64` bytes.
2. With the exact `989` windows and `|R| = 2²⁴`, Attack 7 averages `65536 / 989` bytes. -/
theorem citizenship_tarsnap_expected_bytes :
    tarsnapWindowBound tarsnapMaxChunkSize = 989 ∧
    (let pApprox : ℝ≥0∞ := ((2 ^ 8 * 2 ^ 10 : ℕ) : ℝ≥0∞) / ((2 ^ 24 : ℕ) : ℝ≥0∞)
     have hp1 : pApprox ≤ 1 := by
       dsimp only [pApprox]
       exact ENNReal.div_le_of_le_mul (by norm_num)
     MarkovChain.hittingTime (eliminationChain 1 pApprox hp1) 0 (Fin.last 1) = 2 ^ 6) ∧
    (let pExact : ℝ≥0∞ := ((2 ^ 8 * 989 : ℕ) : ℝ≥0∞) / ((2 ^ 24 : ℕ) : ℝ≥0∞)
     have hp2 : pExact ≤ 1 := by
       dsimp only [pExact]
       exact ENNReal.div_le_of_le_mul (by norm_num)
     MarkovChain.hittingTime (eliminationChain 1 pExact hp2) 0 (Fin.last 1) = 65536 / 989) := by
  refine ⟨tarsnapWindowBound_maxChunkSize, ?_, ?_⟩
  · intro pApprox hp1
    have hlen := attack7_expected_suffix_length 2 (2 ^ 8) (2 ^ 10) (2 ^ 24)
      (by decide) (by decide) (by decide)
    simp only [Nat.reduceSub, Nat.cast_one, one_mul] at hlen
    rw [hlen]
    have h24 : ((2 ^ 24 : ℕ) : ℝ≥0∞) = (2 ^ 18 : ℝ≥0∞) * (2 ^ 6 : ℝ≥0∞) := by norm_num
    have h18 : ((2 ^ 8 * 2 ^ 10 : ℕ) : ℝ≥0∞) = (2 ^ 18 : ℝ≥0∞) := by norm_num
    rw [h24, h18, ENNReal.div_eq_inv_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · intro pExact hp2
    have hlen := attack7_expected_suffix_length 2 (2 ^ 8) 989 (2 ^ 24)
      (by decide) (by decide) (by decide)
    simp only [Nat.reduceSub, Nat.cast_one, one_mul] at hlen
    rw [hlen]
    have h24 : ((2 ^ 24 : ℕ) : ℝ≥0∞) = (256 : ℝ≥0∞) * 65536 := by norm_num
    have hden : ((2 ^ 8 * 989 : ℕ) : ℝ≥0∞) = (256 : ℝ≥0∞) * 989 := by norm_num
    rw [h24, hden, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [mul_comm (256 : ℝ≥0∞)⁻¹, mul_assoc, ← mul_assoc (256 : ℝ≥0∞)⁻¹,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Concrete unconditional non-vacuity witness for Attack 7
(`attack7_first_chunk_lengths_injective`) on a 3-candidate binary-alphabet CDC scheme
(`C = {[0,0], [0,1], [1,0]}` of fixed length `2`, prefix `[1]`), executing two elimination steps
and one filler step to reach `rem = {[1,0]}` and strictly distinct `cdcChunk` first chunk lengths
`4, 6, ≥ 7`. -/
theorem post_parametrization_nonvacuity :
    ∃ (shouldSplit : List Bool → Bool) (p s : List Bool) (C rem : Finset (List Bool)),
      C.card = 3 ∧ rem.card = 1 ∧
      Attack7Trace shouldSplit p C rem s ∧
      Set.InjOn
        (fun c : List Bool ↦
          (cdcChunk shouldSplit (p ++ c ++ s ++ [false])).head?.map List.length)
        ↑C := by
  let shouldSplit : List Bool → Bool := fun buf ↦
    decide (buf = [true, false, false, false] ∨
            buf = [true, false, true, false, true, true])
  let p : List Bool := [true]
  let c₁ : List Bool := [false, false]
  let c₂ : List Bool := [false, true]
  let c₃ : List Bool := [true, false]
  let C : Finset (List Bool) := {c₁, c₂, c₃}
  have ht0 : Attack7Trace shouldSplit p C C [] := Attack7Trace.refl
  have ht1 : Attack7Trace shouldSplit p C (C.erase c₁) [false] :=
    Attack7Trace.elim false c₁ ht0 (by decide) (by decide) (by
      intro c hc hne
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact (hne rfl).elim
      · decide
      · decide)
  have ht2 : Attack7Trace shouldSplit p C (C.erase c₁) [false, true] :=
    Attack7Trace.filler true ht1 (by
      intro c hc
      simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc.2 with rfl | rfl | rfl
      · exact (hc.1 rfl).elim
      · decide
      · decide)
  have ht3 : Attack7Trace shouldSplit p C ((C.erase c₁).erase c₂) [false, true, true] :=
    Attack7Trace.elim true c₂ ht2 (by decide) (by decide) (by
      intro c hc hne
      simp only [C, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc.2 with rfl | rfl | rfl
      · exact (hc.1 rfl).elim
      · exact (hne rfl).elim
      · decide)
  have hinj := attack7_first_chunk_lengths_injective shouldSplit p C ((C.erase c₁).erase c₂) 2
    [false, true, true] [false]
    (by intro c hc; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc;
        rcases hc with rfl | rfl | rfl <;> rfl)
    (by intro c hc k hk1 hkle
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by
          rcases hc with rfl | rfl | rfl <;> simp [p, c₁, c₂, c₃] at hkle <;> omega
        rcases hc with rfl | rfl | rfl <;> rcases hk_cases with rfl | rfl | rfl <;> decide)
    ht3 (by decide) (List.cons_ne_nil _ _)
  exact ⟨shouldSplit, p, [false, true, true], C, (C.erase c₁).erase c₂,
    by decide, by decide, ht3, hinj⟩

end Papers.arxiv_2504_02095
