module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Eren Arpaci, Raouf Boutaba, Florian
   Kerschbaum, "Over-Threshold Multiparty Private Set Intersection for Collaborative Network
   Intrusion Detection", arXiv:2510.12045, https://arxiv.org/abs/2510.12045. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Lagrange

/-!
# Core Definitions for OT-MP-PSI (`arXiv:2510.12045`)

This module formalizes the cryptographic primitives, ideal functionalities, and protocol table
constructions from Sections 2–4 and Appendix A.2 of Arpaci, Boutaba, and Kerschbaum,
*"Over-Threshold Multiparty Private Set Intersection for Collaborative Network Intrusion
Detection"* (`arXiv:2510.12045`):

- **Shamir secret sharing & Lagrange interpolation** (`main.tex:121-136`, Equations (2)–(3)) and
  the non-interactive zero-secret sharing polynomial (`main.tex:278-281`, Equation (4)/`eq:poly2`),
  built directly on `Cslib.Crypto.Protocols.SecretSharing.Shamir` and
  `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear`.
- **Single-key and multi-key 2HashDH OPRF** (`main.tex:137-155`) built on
  `CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman`, together with the **OPR-SS functionality**
  $\mathcal{F}_{\mathrm{OPR\text{-}SS}}$ (`main.tex:156-185`, Figure `func:opr-ss`).
- **OT-MP-PSI ideal functionality** $\mathcal{F}_{\mathrm{OT\text{-}MP\text{-}PSI}}$
  (`main.tex:203-239`, Figure `func:otmpsi`), wrapped as a
  `Cslib.Crypto.Protocols.MPC.Functionality`.
- **Hashing table constructions** for single insertion (`main.tex:304-318`, `eq:share`) and double
  insertion (`main.tex:736-740`, Appendix `sec:doubleinsert`), plus Aggregator Lagrange
  reconstruction, exact false-positive probability `1 / |F|`, and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2510_12045

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.OPRF
open Cslib.Crypto.Protocols.MPC
open Cslib.Probability
open scoped ENNReal

/-! ### 1. Shamir Secret Sharing, Zero-Secret Polynomials & False-Positive Probability -/

section ShamirSection

/-- Canonical Shamir secret-sharing parameters over `ZMod q` for `N` participants with
reconstruction threshold `t` (`1 ≤ t ≤ N < q`, prime `q`), using public evaluation points
`1, 2, ..., N ∈ ZMod q` (`main.tex:124-133`). Note that `Cslib`'s `Params.threshold` is the degree
`t - 1`, so `Shamir.authorized params S ↔ t ≤ S.card`. -/
@[expose, reducible] def shamirParams (q N t : ℕ) [Fact q.Prime]
    (ht : 1 ≤ t) (htN : t ≤ N) (hNq : N < q) :
    Shamir.Params (ZMod q) (Fin N) where
  threshold := t - 1
  threshold_lt_card := by
    rw [Fintype.card_fin]
    omega
  point i := ((i.val + 1 : ℕ) : ZMod q)
  point_injective i j hij := by
    have hlt_i : i.val + 1 < q := by omega
    have hlt_j : j.val + 1 < q := by omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hlt_i, ZMod.val_natCast_of_lt hlt_j] at hval
    exact Fin.ext (by omega)
  point_nonzero i := by
    have hlt : i.val + 1 < q := by omega
    have hpos : 0 < i.val + 1 := Nat.succ_pos _
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega

/-- Authorization for `shamirParams q N t` holds iff a subset has at least `t` participants. -/
theorem authorized_shamirParams_iff {q N t : ℕ} [Fact q.Prime] (ht : 1 ≤ t) (htN : t ≤ N)
    (hNq : N < q) (S : Finset (Fin N)) :
    Shamir.authorized (shamirParams q N t ht htN hNq) S ↔ t ≤ S.card := by
  change t - 1 + 1 ≤ S.card ↔ t ≤ S.card
  omega

/-- Evaluation point of participant `i` under `shamirParams`. -/
theorem shamirParams_point {q N t : ℕ} [Fact q.Prime] (ht : 1 ≤ t) (htN : t ≤ N)
    (hNq : N < q) (i : Fin N) :
    (shamirParams q N t ht htN hNq).point i = ((i.val + 1 : ℕ) : ZMod q) := by
  rfl

/-- Explicit product-form Lagrange weight at `0` for injective evaluation points `x : ι → F`,
matching Equation (3) (`eq:lagrange`, `main.tex:132`):
`λ_i = ∏_{j ≠ i} (-x_j) / (x_i - x_j)`. -/
theorem lagrangeWeightAtZero_eq_prod {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (x : ι → F) (i : ι) :
    Shamir.Polynomial.lagrangeWeightAtZero x i =
      ∏ j ∈ Finset.univ.erase i, (-x j) / (x i - x j) := by
  rw [Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis, Lagrange.eval_basis]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [zero_sub]

/-- Explicit Lagrange interpolation formula (`eq:lagrange`, `main.tex:132`):
`V = ∑_{i ∈ S} V_i · ∏_{j ∈ S, j ≠ i} (-x_j) / (x_i - x_j)`. -/
theorem reconstruct_eq_lagrange_sum {F Party : Type*} [Field F] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (S : Finset Party) (σ : S → F) :
    Shamir.reconstruct params S σ =
      ∑ i : S, σ i * ∏ j ∈ Finset.univ.erase i,
        (-params.point j) / (params.point i - params.point j) := by
  change Shamir.Polynomial.reconstruct (fun i : S => params.point i) σ = _
  rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lagrangeWeightAtZero_eq_prod]

/-- Iterated keyed hash function `H_K^j(s)` (`main.tex:282`), with `iteratedKeyedHash H K 0 s = s`
and `iteratedKeyedHash H K (j + 1) s = H K (iteratedKeyedHash H K j s)`. -/
def iteratedKeyedHash {Key α : Type*} (H : Key → α → α) (K : Key) (j : ℕ) (s : α) : α :=
  (H K)^[j] s

@[simp] theorem iteratedKeyedHash_zero {Key α : Type*} (H : Key → α → α) (K : Key) (s : α) :
    iteratedKeyedHash H K 0 s = s := by
  rfl

@[simp] theorem iteratedKeyedHash_succ {Key α : Type*} (H : Key → α → α) (K : Key) (j : ℕ)
    (s : α) :
    iteratedKeyedHash H K (j + 1) s = H K (iteratedKeyedHash H K j s) := by
  simp only [iteratedKeyedHash, Function.iterate_succ_apply']

/-- The `t - 1` polynomial coefficients `(H_K^1(s), ..., H_K^{t-1}(s))` embedded in the field `F`
for the non-interactive zero-secret sharing polynomial (`eq:poly2`, `main.tex:278-281`). -/
def nonInteractiveCoeffs {Key α F : Type*} (H : Key → α → α) (embed : α → F)
    (K : Key) (deg : ℕ) (s : α) : Fin deg → F :=
  fun m => embed (iteratedKeyedHash H K (m.val + 1) s)

/-- Non-interactive secret share `P_s^K(x) = 0 + ∑_{j=1}^{t-1} H_K^j(s) · x^j` (`eq:poly2`,
`main.tex:280`). -/
def nonInteractivePolyEval {Key α F : Type*} [Semiring F] (H : Key → α → α) (embed : α → F)
    (K : Key) (deg : ℕ) (s : α) (x : F) : F :=
  ∑ m : Fin deg, embed (iteratedKeyedHash H K (m.val + 1) s) * x ^ (m.val + 1)

private theorem tailPolynomial_eq_zero_of_zero {F : Type*} [Field F] {n : ℕ} (hn : n = 0)
    (c : Fin n → F) : Shamir.Polynomial.tailPolynomial (F := F) n c = 0 := by
  by_contra hne
  have hdeg := Shamir.Polynomial.tailPolynomial_degree_lt (F := F) n c
  rw [Polynomial.degree_eq_natDegree hne] at hdeg
  have hlt : (Shamir.Polynomial.tailPolynomial (F := F) n c).natDegree < n := by
    exact_mod_cast hdeg
  omega

/-- The paper's non-interactive share formula `eq:poly2` equals `Cslib`'s `Shamir.share` with
secret `0` and tail coefficients `nonInteractiveCoeffs`. -/
theorem nonInteractivePolyEval_eq_shamir_share {Key α F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (H : Key → α → α) (embed : α → F) (K : Key) (s : α)
    (i : Party) :
    nonInteractivePolyEval H embed K params.threshold s (params.point i) =
      Shamir.share params (nonInteractiveCoeffs H embed K params.threshold s) 0 i := by
  change _ = (Shamir.Polynomial.sharingPolynomial (0 : F)
    (Shamir.Polynomial.tailPolynomial params.threshold
      (nonInteractiveCoeffs H embed K params.threshold s))).eval (params.point i)
  rw [Shamir.Polynomial.sharingPolynomial_eval, zero_add]
  by_cases ht0 : params.threshold = 0
  · have htail0 := tailPolynomial_eq_zero_of_zero (F := F) ht0
      (nonInteractiveCoeffs H embed K params.threshold s)
    simp [nonInteractivePolyEval, ht0, htail0]
  · have hdeg' :
        (Shamir.Polynomial.tailPolynomial (F := F) params.threshold
          (nonInteractiveCoeffs H embed K params.threshold s)).natDegree < params.threshold := by
      have hdeg := Shamir.Polynomial.tailPolynomial_degree_lt (F := F) params.threshold
        (nonInteractiveCoeffs H embed K params.threshold s)
      by_cases h0 : Shamir.Polynomial.tailPolynomial (F := F) params.threshold
          (nonInteractiveCoeffs H embed K params.threshold s) = 0
      · rw [h0, Polynomial.natDegree_zero]
        exact Nat.pos_of_ne_zero ht0
      · rw [Polynomial.degree_eq_natDegree h0] at hdeg
        exact_mod_cast hdeg
    rw [Polynomial.eval_eq_sum_range' hdeg', ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    simp only [Shamir.Polynomial.tailPolynomial_coeff, nonInteractivePolyEval,
      nonInteractiveCoeffs]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

/-- Correctness of zero-secret reconstruction (`main.tex:277-281`): any authorized coalition of at
least `t = params.threshold + 1` participants holding shares of the same element `s` reconstructs
`0`. -/
theorem reconstruct_nonInteractivePolyEval_eq_zero {Key α F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (H : Key → α → α) (embed : α → F) (K : Key) (s : α)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S
      (fun i : S => nonInteractivePolyEval H embed K params.threshold s (params.point i)) = 0 := by
  have hfun :
      (fun i : S => nonInteractivePolyEval H embed K params.threshold s (params.point i)) =
      fun i : S => Shamir.share params (nonInteractiveCoeffs H embed K params.threshold s) 0 i := by
    funext i
    exact nonInteractivePolyEval_eq_shamir_share params H embed K s i.1
  rw [hfun]
  exact Shamir.reconstruct_share_eq_secret params
    (nonInteractiveCoeffs H embed K params.threshold s) 0 hS

/-- Below-threshold share uniformity (`main.tex:122, 386`): under uniform polynomial coefficients,
any coalition `S` with `S.card ≤ params.threshold` (fewer than `t` shares) receives a uniformly
distributed tuple of shares independent of the secret `0`. -/
theorem below_threshold_shares_uniform {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] [DecidableEq Party] (params : Shamir.Params F Party)
    (S : Finset Party) (hS : S.card ≤ params.threshold) (secret : F) :
    (PMF.uniformOfFintype (Shamir.Randomness params)).map
      (fun coeffs (i : S) => Shamir.share params coeffs secret i) =
    PMF.uniformOfFintype (S → F) :=
  Shamir.uniformOfFintype_map_restrict_share params S hS secret

/-- A single party's Shamir share under uniform coefficients is uniformly distributed on `F`
whenever `1 ≤ params.threshold` (`t ≥ 2`). -/
theorem share_single_uniform {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] (params : Shamir.Params F Party)
    (ht : 1 ≤ params.threshold) (secret : F) (i : Party) :
    (PMF.uniformOfFintype (Shamir.Randomness params)).map
      (fun coeffs => Shamir.share params coeffs secret i) =
    PMF.uniformOfFintype F := by
  classical
  have hsub := Shamir.uniformOfFintype_map_restrict_share params {i} (by simpa using ht) secret
  let e : (({i} : Finset Party) → F) ≃ F :=
    Equiv.funUnique ({i} : Finset Party) F
  have heq : (fun coeffs => Shamir.share params coeffs secret i) =
      e ∘ (fun coeffs (j : ({i} : Finset Party)) => Shamir.share params coeffs secret j) := by
    funext coeffs
    rfl
  rw [heq, ← PMF.map_comp, hsub, PMF.uniformOfFintype_map_equiv]

/-- Exact false-positive probability for Lagrange reconstruction (`main.tex:277`): if one coordinate
`j : S` of the share vector `σ : S → F` is replaced by an independent uniformly random field
element `r ∈ F` (e.g., a dummy share or an independent single-party share), then Lagrange
reconstruction yields `0` with probability **exact** `1 / |F|`. -/
theorem reconstruct_update_uniform_eq_zero {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] [DecidableEq Party] (params : Shamir.Params F Party)
    (S : Finset Party) (σ : S → F) (j : S) :
    ((PMF.uniformOfFintype F).map
      (fun r => Shamir.reconstruct params S (Function.update σ j r))) 0 =
    (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hinj : Function.Injective (fun i : S => params.point i) :=
    fun a b hab => Subtype.ext (params.point_injective hab)
  have hnz : ∀ i : S, params.point i ≠ 0 := fun i => params.point_nonzero i.1
  have hw : Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) j ≠ 0 :=
    Shamir.Polynomial.lagrangeWeightAtZero_ne_zero hinj hnz j
  let rest : F := ∑ i ∈ Finset.univ.erase j,
    σ i * Shamir.Polynomial.lagrangeWeightAtZero (fun k : S => params.point k) i
  have hrec : ∀ r : F,
      Shamir.reconstruct params S (Function.update σ j r) =
        r * Shamir.Polynomial.lagrangeWeightAtZero (fun k : S => params.point k) j + rest := by
    intro r
    change Shamir.Polynomial.reconstruct (fun i : S => params.point i) (Function.update σ j r) = _
    rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  let e : F ≃ F :=
    (Equiv.mulRight₀ _ hw).trans (Equiv.addRight rest)
  have hfun : (fun r : F => Shamir.reconstruct params S (Function.update σ j r)) = e := by
    funext r
    exact hrec r
  rw [hfun, PMF.uniformOfFintype_map_equiv, PMF.uniformOfFintype_apply]

end ShamirSection

/-! ### 2. Multi-Key 2HashDH OPRF & OPR-SS Functionality (`main.tex:137-185`) -/

section OPRSSSection

variable {G : Type} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]

/-- Single-key 2HashDH OPRF blinding step `a = H(x)^r` (written additively as `ρ • H(x)`,
`main.tex:145-146`). -/
def twoHashDHBlind (ρ : (ZMod q)ˣ) (h : G) : G :=
  ρ • h

/-- Single-key 2HashDH OPRF key-holder response `b = a^K` (written additively as `K • a`,
`main.tex:146`). -/
def twoHashDHRespond (K : ZMod q) (a : G) : G :=
  K • a

/-- Single-key 2HashDH OPRF unblinding step `b^{1/r}` (written additively as `ρ⁻¹ • b`,
`main.tex:147`). -/
def twoHashDHUnblind (ρ : (ZMod q)ˣ) (b : G) : G :=
  ρ⁻¹ • b

/-- Correctness of 2HashDH OPRF unblinding (`main.tex:146-150`):
`b^{1/r} = (H(x)^r)^{K/r} = H(x)^K`, so `H'(x, b^{1/r}) = H'(x, H(x)^K)`. -/
theorem twoHashDHUnblind_respond_blind (ρ : (ZMod q)ˣ) (K : ZMod q) (h : G) :
    twoHashDHUnblind ρ (twoHashDHRespond K (twoHashDHBlind ρ h)) = K • h := by
  rw [twoHashDHUnblind, twoHashDHRespond, twoHashDHBlind,
    Units.smul_def ρ h, smul_comm K (ρ : ZMod q) h, ← Units.smul_def ρ (K • h), inv_smul_smul]

/-- Multi-key 2HashDH OPRF evaluation (`main.tex:150-154`): combining the unblinded outputs of `k`
key holders holding keys `K : Fin k → ZMod q` equals a single evaluation under the additive sum
key `∑ j, K j`. -/
theorem multiKeyOPRF_sum_eq {k : ℕ} (K : Fin k → ZMod q) (ρ : Fin k → (ZMod q)ˣ) (h : G) :
    (∑ j : Fin k, twoHashDHUnblind (ρ j) (twoHashDHRespond (K j) (twoHashDHBlind (ρ j) h))) =
      (∑ j : Fin k, K j) • h := by
  simp only [twoHashDHUnblind_respond_blind, Finset.sum_smul]

/-- Multi-key 2HashDH OPRF sender privacy (`main.tex:140-150`, directly recalling
`CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman.uniformOfFintype_bind_units_smul_of_ne_zero`):
for prime `q`, generator `g`, and nonzero hashed input `h ≠ 0`, the blinded message `twoHashDHBlind
ρ h` is identically distributed to `ρ • g` independent of `h`. -/
theorem twoHashDHBlind_law [NeZero q] [Fact q.Prime] {g h : G} {α : Type*}
    (hg : Function.Surjective fun c : ZMod q => c • g) (hh : h ≠ 0) (f : G → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun ρ => f (twoHashDHBlind ρ h)) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun ρ => f (ρ • g) :=
  uniformOfFintype_bind_units_smul_of_ne_zero hg hh f

/-- OPR-SS polynomial evaluation (`func:opr-ss`, `main.tex:173`):
`P_s^{K_1, ..., K_k}(i) = V + ∑_{m=1}^{t-1} i^m · embed((∑_{j=1}^k K_{j,m}) • H(s))`. -/
def oprssShare {α F : Type*} [Semiring F] {k deg : ℕ}
    (H : α → G) (embed : G → F) (V : F)
    (K : Fin k → Fin deg → ZMod q) (s : α) (x : F) : F :=
  V + ∑ m : Fin deg, x ^ (m.val + 1) * embed ((∑ j : Fin k, K j m) • H s)

/-- OPR-SS share coefficients viewed as a `Shamir.Randomness` vector. -/
def oprssCoeffs {α F : Type*} {k deg : ℕ} (H : α → G) (embed : G → F)
    (K : Fin k → Fin deg → ZMod q) (s : α) : Fin deg → F :=
  fun m => embed ((∑ j : Fin k, K j m) • H s)

/-- `oprssShare` coincides with `Cslib`'s `Shamir.share` for secret `V` and coefficients
`oprssCoeffs`. -/
theorem oprssShare_eq_shamir_share {α F Party : Type*} [Field F] [Fintype Party] {k : ℕ}
    (params : Shamir.Params F Party) (H : α → G) (embed : G → F) (V : F)
    (K : Fin k → Fin params.threshold → ZMod q) (s : α) (i : Party) :
    oprssShare H embed V K s (params.point i) =
      Shamir.share params (oprssCoeffs H embed K s) V i := by
  change _ = (Shamir.Polynomial.sharingPolynomial V
    (Shamir.Polynomial.tailPolynomial params.threshold
      (oprssCoeffs H embed K s))).eval (params.point i)
  rw [Shamir.Polynomial.sharingPolynomial_eval, oprssShare]
  by_cases ht0 : params.threshold = 0
  · have htail0 := tailPolynomial_eq_zero_of_zero (F := F) ht0 (oprssCoeffs H embed K s)
    simp [ht0, htail0]
  · have hdeg' :
        (Shamir.Polynomial.tailPolynomial (F := F) params.threshold
          (oprssCoeffs H embed K s)).natDegree < params.threshold := by
      have hdeg := Shamir.Polynomial.tailPolynomial_degree_lt (F := F) params.threshold
        (oprssCoeffs H embed K s)
      by_cases h0 : Shamir.Polynomial.tailPolynomial (F := F) params.threshold
          (oprssCoeffs H embed K s) = 0
      · rw [h0, Polynomial.natDegree_zero]
        exact Nat.pos_of_ne_zero ht0
      · rw [Polynomial.degree_eq_natDegree h0] at hdeg
        exact_mod_cast hdeg
    rw [Polynomial.eval_eq_sum_range' hdeg', ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Shamir.Polynomial.tailPolynomial_coeff, oprssCoeffs]
    ring

/-- Correctness of OPR-SS reconstruction (`func:opr-ss`, `main.tex:158-184`): any authorized
coalition of `≥ t = params.threshold + 1` participants with the same input `s` reconstructs the
secret `V` (in particular `0` when `V = 0`). -/
theorem reconstruct_oprssShare_eq_secret {α F Party : Type*} [Field F] [Fintype Party] {k : ℕ}
    (params : Shamir.Params F Party) (H : α → G) (embed : G → F) (V : F)
    (K : Fin k → Fin params.threshold → ZMod q) (s : α)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S
      (fun i : S => oprssShare H embed V K s (params.point i)) = V := by
  have hfun :
      (fun i : S => oprssShare H embed V K s (params.point i)) =
      fun i : S => Shamir.share params (oprssCoeffs H embed K s) V i := by
    funext i
    exact oprssShare_eq_shamir_share params H embed V K s i.1
  rw [hfun]
  exact Shamir.reconstruct_share_eq_secret params (oprssCoeffs H embed K s) V hS

end OPRSSSection

/-! ### 3. Ideal OT-MP-PSI Functionality (`func:otmpsi`, `main.tex:203-239`) -/

section FunctionalitySection

variable {α : Type*} [DecidableEq α] {N : ℕ}

/-- Number of participants whose input set contains `s`. -/
def elementMultiplicity (S : Fin N → Finset α) (s : α) : ℕ :=
  (Finset.univ.filter fun i : Fin N => s ∈ S i).card

/-- Semantic characterization of `elementMultiplicity`. -/
theorem elementMultiplicity_eq (S : Fin N → Finset α) (s : α) :
    elementMultiplicity S s = (Finset.univ.filter fun i : Fin N => s ∈ S i).card := by rfl

/-- The over-threshold intersection set `I = {s | s appears in at least t of S_1, ..., S_N}`
(`func:otmpsi`, `main.tex:220`). -/
def overThresholdSet (t : ℕ) (S : Fin N → Finset α) : Finset α :=
  (Finset.univ.biUnion S).filter fun s => t ≤ elementMultiplicity S s

/-- Characterization of membership in `overThresholdSet` for `t ≥ 1`. -/
theorem mem_overThresholdSet_iff {t : ℕ} (ht : 1 ≤ t) (S : Fin N → Finset α) (s : α) :
    s ∈ overThresholdSet t S ↔ t ≤ elementMultiplicity S s := by
  simp only [overThresholdSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hmul
  have hpos : 0 < (Finset.univ.filter fun i : Fin N => s ∈ S i).card := by
    unfold elementMultiplicity at hmul
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- The participation indicator vector `(b_1, ..., b_N)` of an element `s`, with `b_i = true` iff
`s ∈ S_i` (`func:otmpsi`, `main.tex:223-228`). -/
def participationVector (S : Fin N → Finset α) (s : α) : Fin N → Bool :=
  fun i => decide (s ∈ S i)

/-- Coordinate evaluation of `participationVector`. -/
theorem participationVector_apply (S : Fin N → Finset α) (s : α) (i : Fin N) :
    participationVector S s i = decide (s ∈ S i) := by rfl

/-- Aggregator's ideal output `B` as a finite set of participation vectors (`func:otmpsi`,
`main.tex:223-228`). -/
def aggregatorOutputSet (t : ℕ) (S : Fin N → Finset α) : Finset (Fin N → Bool) :=
  (overThresholdSet t S).image (participationVector S)

/-- Aggregator's ideal output `B` as a multiset of participation vectors (matching `main.tex:386`,
which iterates over each `s ∈ I`). -/
def aggregatorOutputMultiset (t : ℕ) (S : Fin N → Finset α) : Multiset (Fin N → Bool) :=
  (overThresholdSet t S).val.map (participationVector S)

/-- Characterization of `aggregatorOutputMultiset` when `overThresholdSet` is a singleton `{s}`. -/
theorem aggregatorOutputMultiset_of_singleton {t : ℕ} {S : Fin N → Finset α} {s : α}
    (hI : overThresholdSet t S = {s}) :
    aggregatorOutputMultiset t S = {participationVector S s} := by
  simp [aggregatorOutputMultiset, hI]

/-- Participant `P_i`'s ideal output `I ∩ S_i` (`func:otmpsi`, `main.tex:230`). -/
def participantOutput (t : ℕ) (S : Fin N → Finset α) (i : Fin N) : Finset α :=
  overThresholdSet t S ∩ S i

/-- Characterization of `participantOutput`. -/
theorem participantOutput_eq (t : ℕ) (S : Fin N → Finset α) (i : Fin N) :
    participantOutput t S i = overThresholdSet t S ∩ S i := by rfl

end FunctionalitySection

/-- Party input types for `N` participants (`0..N-1`), Aggregator (`N`), and `k` key holders
(`N+1..N+k`) in `Cslib.Crypto.Protocols.MPC`. -/
@[expose] def OTMPPSIIn (α : Type) (N k : ℕ) : Fin (k + 1 + N) → Type :=
  fun p => if p.val < N then Finset α else Unit

/-- Input type for participant index `p.val < N`. -/
theorem OTMPPSIIn_of_lt {α : Type} {N k : ℕ} {p : Fin (k + 1 + N)} (hp : p.val < N) :
    OTMPPSIIn α N k p = Finset α := by
  simp [OTMPPSIIn, hp]

/-- Input type for non-participant index `¬ p.val < N`. -/
theorem OTMPPSIIn_of_ge {α : Type} {N k : ℕ} {p : Fin (k + 1 + N)} (hp : ¬ p.val < N) :
    OTMPPSIIn α N k p = Unit := by
  simp [OTMPPSIIn, hp]

/-- Party output types for `N` participants (`I ∩ S_i`), Aggregator (`B` as multiset of bitvectors,
which strictly subsumes set `B`), and `k` key holders (`Unit`). -/
@[expose] def OTMPPSIOut (α : Type) (N k : ℕ) : Fin (k + 1 + N) → Type :=
  fun p =>
    if p.val < N then Finset α
    else if p.val = N then Multiset (Fin N → Bool)
    else Unit

/-- Output type for participant index `p.val < N`. -/
theorem OTMPPSIOut_of_lt {α : Type} {N k : ℕ} {p : Fin (k + 1 + N)} (hp : p.val < N) :
    OTMPPSIOut α N k p = Finset α := by
  simp [OTMPPSIOut, hp]

/-- Output type for the Aggregator index `p.val = N`. -/
theorem OTMPPSIOut_of_eq {α : Type} {N k : ℕ} {p : Fin (k + 1 + N)} (hp : p.val = N) :
    OTMPPSIOut α N k p = Multiset (Fin N → Bool) := by
  simp [OTMPPSIOut, hp]

/-- Output type for key-holder indices `¬ p.val < N` and `p.val ≠ N`. -/
theorem OTMPPSIOut_of_gt {α : Type} {N k : ℕ} {p : Fin (k + 1 + N)}
    (hp1 : ¬ p.val < N) (hp2 : p.val ≠ N) :
    OTMPPSIOut α N k p = Unit := by
  simp [OTMPPSIOut, hp1, hp2]

/-- Extract the `N` participant sets from an `MPC` input tuple. -/
@[expose] def extractParticipantSets {α : Type} {N k : ℕ}
    (x : (p : Fin (k + 1 + N)) → OTMPPSIIn α N k p) : Fin N → Finset α :=
  fun i =>
    have hi : (⟨i.val, by omega⟩ : Fin (k + 1 + N)).val < N := i.isLt
    cast (OTMPPSIIn_of_lt hi) (x ⟨i.val, by omega⟩)

/-- Coordinate evaluation of `extractParticipantSets`. -/
theorem extractParticipantSets_apply {α : Type} {N k : ℕ}
    (x : (p : Fin (k + 1 + N)) → OTMPPSIIn α N k p) (i : Fin N) :
    extractParticipantSets x i =
      cast (OTMPPSIIn_of_lt (p := (⟨i.val, by omega⟩ : Fin (k + 1 + N))) i.isLt)
        (x ⟨i.val, by omega⟩) := by
  rfl

/-- Deterministic ideal OT-MP-PSI functionality $\mathcal{F}_{\mathrm{OT\text{-}MP\text{-}PSI}}$
(`func:otmpsi`, `main.tex:203-239`) as a `Cslib.Crypto.Protocols.MPC.Functionality`.
Notice that when `|I| ≤ 1`, the multiset output and set output carry identical information. -/
noncomputable def otmppsiFunctionality (α : Type) [DecidableEq α] (N k t : ℕ) :
    Functionality (k + 1 + N) (OTMPPSIIn α N k) (OTMPPSIOut α N k) :=
  Functionality.ofDeterministic fun x p =>
    let S := extractParticipantSets x
    if h1 : p.val < N then
      cast (OTMPPSIOut_of_lt h1).symm (participantOutput t S ⟨p.val, h1⟩)
    else if h2 : p.val = N then
      cast (OTMPPSIOut_of_eq h2).symm (aggregatorOutputMultiset t S)
    else
      cast (OTMPPSIOut_of_gt h1 h2).symm ()

/-- Two input profiles with identical per-participant and Aggregator ideal outputs induce the
exact same `otmppsiFunctionality` distribution. -/
theorem otmppsiFunctionality_eq_of_outputs {α : Type} [DecidableEq α] {N k t : ℕ}
    {x₁ x₂ : (p : Fin (k + 1 + N)) → OTMPPSIIn α N k p}
    (hpart : ∀ i : Fin N,
      participantOutput t (extractParticipantSets x₁) i =
        participantOutput t (extractParticipantSets x₂) i)
    (hagg : aggregatorOutputMultiset t (extractParticipantSets x₁) =
      aggregatorOutputMultiset t (extractParticipantSets x₂)) :
    otmppsiFunctionality α N k t x₁ = otmppsiFunctionality α N k t x₂ := by
  unfold otmppsiFunctionality Functionality.ofDeterministic
  congr 1
  funext p
  dsimp only
  split_ifs with h1 h2
  · exact congrArg _ (hpart ⟨p.val, h1⟩)
  · exact congrArg _ hagg
  · rfl

/-! ### 4. Hashing Scheme Tables & Aggregator Reconstruction (`main.tex:304-321, 736-740`) -/

section HashingTableSection

/-- An element `s ∈ S` strictly wins its bin under `(h, H)` if every other element `s' ∈ S`
mapping to `h s` has a strictly larger ordering hash `H s < H s'` (`main.tex:352`). -/
def IsStrictBinWinner {α : Type*} {B R : ℕ} (h : α → Fin B) (H : α → Fin R)
    (S : Finset α) (s : α) : Prop :=
  s ∈ S ∧ ∀ s' ∈ S, s' ≠ s → h s' = h s → H s < H s'

/-- An element `s ∈ S` is a minimal-order element in its bin under `(h, H)` (`eq:share`,
`main.tex:310-311`). -/
def IsWeakBinWinner {α : Type*} {B R : ℕ} (h : α → Fin B) (H : α → Fin R)
    (S : Finset α) (s : α) : Prop :=
  s ∈ S ∧ ∀ s' ∈ S, h s' = h s → H s ≤ H s'

/-- Every strict bin winner is a weak bin winner. -/
theorem IsStrictBinWinner.isWeak {α : Type*} {B R : ℕ} {h : α → Fin B} {H : α → Fin R}
    {S : Finset α} {s : α} (hs : IsStrictBinWinner h H S s) : IsWeakBinWinner h H S s := by
  refine ⟨hs.1, fun s' hs' hbin => ?_⟩
  by_cases heq : s' = s
  · subst heq; exact le_rfl
  · exact le_of_lt (hs.2 s' hs' heq hbin)

/-- Deterministic selection of the bin-winning element in bin `b` under `(h, H)`, breaking exact
hash ties by the linear order on `α`. Whenever a strict bin winner `s` exists in bin `b`, this
returns `some s`. -/
def pickBinElement {α : Type*} [LinearOrder α] {B R : ℕ}
    (h : α → Fin B) (H : α → Fin R) (S : Finset α) (b : Fin B) : Option α :=
  let C := S.filter fun s => h s = b
  if hC : C.Nonempty then
    let minRank := (C.image H).min' (hC.image H)
    let winners := C.filter fun s => H s = minRank
    have hw : winners.Nonempty := by
      have hm : minRank ∈ C.image H := Finset.min'_mem (C.image H) (hC.image H)
      obtain ⟨s, hsC, hsH⟩ := Finset.mem_image.mp hm
      exact ⟨s, Finset.mem_filter.mpr ⟨hsC, hsH⟩⟩
    some (winners.min' hw)
  else
    none

/-- `pickBinElement` returns `none` iff no element of `S` hashes to bin `b`. -/
theorem pickBinElement_eq_none_iff {α : Type*} [LinearOrder α] {B R : ℕ}
    (h : α → Fin B) (H : α → Fin R) (S : Finset α) (b : Fin B) :
    pickBinElement h H S b = none ↔ ∀ s ∈ S, h s ≠ b := by
  unfold pickBinElement
  by_cases hC : (S.filter fun s => h s = b).Nonempty
  · simp only [dite_eq_left hC, reduceCtorEq, false_iff, not_forall, not_not]
    obtain ⟨s, hs⟩ := hC
    exact ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
  · simp only [dite_eq_right hC, true_iff]
    intro s hs hsb
    exact hC ⟨s, Finset.mem_filter.mpr ⟨hs, hsb⟩⟩

/-- If `pickBinElement` returns `some s`, then `s` is a weak bin winner in `S` at bin `b`. -/
theorem pickBinElement_eq_some_spec {α : Type*} [LinearOrder α] {B R : ℕ}
    {h : α → Fin B} {H : α → Fin R} {S : Finset α} {b : Fin B} {s : α}
    (hpick : pickBinElement h H S b = some s) :
    h s = b ∧ IsWeakBinWinner h H S s := by
  unfold pickBinElement at hpick
  by_cases hC : (S.filter fun x => h x = b).Nonempty
  · simp only [dite_eq_left hC, Option.some.injEq] at hpick
    set C := S.filter fun x => h x = b
    set minRank := (C.image H).min' (hC.image H)
    set winners := C.filter fun x => H x = minRank
    have hw : winners.Nonempty := by
      have hm : minRank ∈ C.image H := Finset.min'_mem (C.image H) (hC.image H)
      obtain ⟨x, hxC, hxH⟩ := Finset.mem_image.mp hm
      exact ⟨x, Finset.mem_filter.mpr ⟨hxC, hxH⟩⟩
    have hs_mem : s ∈ winners := hpick ▸ Finset.min'_mem winners hw
    have hsC : s ∈ C := (Finset.mem_filter.mp hs_mem).1
    have hsH : H s = minRank := (Finset.mem_filter.mp hs_mem).2
    have hsS : s ∈ S := (Finset.mem_filter.mp hsC).1
    have hsb : h s = b := (Finset.mem_filter.mp hsC).2
    refine ⟨hsb, hsS, fun s' hs' hbin => ?_⟩
    rw [hsH]
    exact Finset.min'_le (C.image H) (H s')
      (Finset.mem_image.mpr ⟨s', Finset.mem_filter.mpr ⟨hs', hbin.trans hsb⟩, rfl⟩)
  · simp [dite_eq_right hC] at hpick

/-- Every element selected by `pickBinElement` belongs to `S`. -/
theorem pickBinElement_mem {α : Type*} [LinearOrder α] {B R : ℕ}
    {h : α → Fin B} {H : α → Fin R} {S : Finset α} {b : Fin B} {s : α}
    (hpick : pickBinElement h H S b = some s) : s ∈ S :=
  (pickBinElement_eq_some_spec hpick).2.1

/-- If `s` is a strict bin winner in `S`, then `pickBinElement` at bin `h s` returns `some s`. -/
theorem pickBinElement_of_strictWinner {α : Type*} [LinearOrder α] {B R : ℕ}
    {h : α → Fin B} {H : α → Fin R} {S : Finset α} {s : α}
    (hs : IsStrictBinWinner h H S s) :
    pickBinElement h H S (h s) = some s := by
  have hC : (S.filter fun x => h x = h s).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨hs.1, rfl⟩⟩
  unfold pickBinElement
  simp only [dite_eq_left hC, Option.some.injEq]
  set C := S.filter fun x => h x = h s
  set minRank := (C.image H).min' (hC.image H)
  set winners := C.filter fun x => H x = minRank
  have hw : winners.Nonempty := by
    have hm : minRank ∈ C.image H := Finset.min'_mem (C.image H) (hC.image H)
    obtain ⟨x, hxC, hxH⟩ := Finset.mem_image.mp hm
    exact ⟨x, Finset.mem_filter.mpr ⟨hxC, hxH⟩⟩
  have hmin : minRank = H s := by
    apply le_antisymm
    · exact Finset.min'_le (C.image H) (H s)
        (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs.1, rfl⟩, rfl⟩)
    · refine Finset.le_min' (C.image H) (hC.image H) (H s) ?_
      intro r hr
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hr
      exact hs.isWeak.2 x (Finset.mem_filter.mp hxC).1 (Finset.mem_filter.mp hxC).2
  have hsub : winners = {s} := by
    ext x
    simp only [winners, Finset.mem_filter, Finset.mem_singleton, C, hmin]
    constructor
    · rintro ⟨⟨hxS, hxh⟩, hxH⟩
      by_contra hne
      have hlt := hs.2 x hxS hne hxh
      exact ne_of_lt hlt hxH.symm
    · rintro rfl
      exact ⟨⟨hs.1, rfl⟩, rfl⟩
  have hmem : winners.min' hw ∈ ({s} : Finset α) := hsub ▸ Finset.min'_mem winners hw
  exact Finset.mem_singleton.mp hmem

/-- On a 2-element set `{0, x} ⊆ Fin n` (`x ≠ 0`), element `0` wins bin `h 0` under
`pickBinElement h H` iff `x` does not strictly block `0` (`¬ (h x = h 0 ∧ H x < H 0)`). -/
theorem pickBinElement_pair_zero_at_zero {n B R : ℕ} [NeZero n]
    (h : Fin n → Fin B) (H : Fin n → Fin R) {x : Fin n} (hx : x ≠ 0) :
    pickBinElement h H ({0, x} : Finset (Fin n)) (h 0) =
      if h x = h 0 ∧ H x < H 0 then some x else some 0 := by
  by_cases hblk : h x = h 0 ∧ H x < H 0
  · rw [ite_eq_left hblk]
    have hsw : IsStrictBinWinner h H ({0, x} : Finset (Fin n)) x := by
      refine ⟨by simp, fun y hy hne _ => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hblk.2
      · exact absurd (Finset.mem_singleton.mp hy') hne
    rw [← hblk.1]
    exact pickBinElement_of_strictWinner hsw
  · rw [ite_eq_right hblk]
    by_cases hsame : h x = h 0
    · by_cases hlt : H 0 < H x
      · have hsw : IsStrictBinWinner h H ({0, x} : Finset (Fin n)) 0 := by
          refine ⟨by simp, fun y hy hne _ => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hne
          · rw [Finset.mem_singleton.mp hy']; exact hlt
        exact pickBinElement_of_strictWinner hsw
      · have heq : H x = H 0 :=
          le_antisymm (not_lt.mp hlt) (not_lt.mp fun hlt' => hblk ⟨hsame, hlt'⟩)
        unfold pickBinElement
        have hC : (({0, x} : Finset (Fin n)).filter fun y => h y = h 0).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨by simp, rfl⟩⟩
        simp only [dite_eq_left hC, Option.some.injEq]
        set C := ({0, x} : Finset (Fin n)).filter fun y => h y = h 0
        have hCeq : C = {0, x} := by
          ext y
          simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            and_iff_left_iff_imp]
          rintro (rfl | rfl)
          · rfl
          · exact hsame
        set minRank := (C.image H).min' (hC.image H)
        have hmin : minRank = H 0 := by
          have himg : C.image H = {H 0} := by
            rw [hCeq]
            ext r
            simp [heq]
          have hmem : minRank ∈ ({H 0} : Finset (Fin R)) := himg ▸ Finset.min'_mem _ _
          exact Finset.mem_singleton.mp hmem
        set winners := C.filter fun y => H y = minRank
        have h0mem : (0 : Fin n) ∈ winners := Finset.mem_filter.mpr ⟨by simp [hCeq], hmin.symm⟩
        exact le_antisymm (Finset.min'_le winners 0 h0mem) (Fin.zero_le _)
    · have hsw : IsStrictBinWinner h H ({0, x} : Finset (Fin n)) 0 := by
        refine ⟨by simp, fun y hy hne hbin => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hne
        · rw [Finset.mem_singleton.mp hy'] at hbin
          exact absurd hbin hsame
      exact pickBinElement_of_strictWinner hsw

/-- On `{0, x} ⊆ Fin n`, at any bin `b ≠ h 0`, `pickBinElement` selects `some x` if `h x = b`
and `none` otherwise. -/
theorem pickBinElement_pair_zero_of_ne {n B R : ℕ} [NeZero n]
    (h : Fin n → Fin B) (H : Fin n → Fin R) (x : Fin n) {b : Fin B} (hb : b ≠ h 0) :
    pickBinElement h H ({0, x} : Finset (Fin n)) b = if h x = b then some x else none := by
  by_cases hxb : h x = b
  · rw [ite_eq_left hxb]
    have hsw : IsStrictBinWinner h H ({0, x} : Finset (Fin n)) x := by
      refine ⟨by simp, fun y hy hne hbin => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd (hxb.symm.trans hbin.symm) hb
      · exact absurd (Finset.mem_singleton.mp hy') hne
    rw [← hxb]
    exact pickBinElement_of_strictWinner hsw
  · rw [ite_eq_right hxb, pickBinElement_eq_none_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hb.symm
    · rw [Finset.mem_singleton.mp hy']; exact hxb

/-- Reversed ordering hash `R - 1 - H(s)` used in Appendix A.1 and A.2 (`main.tex:724, 739`). -/
def revRank {R : ℕ} (r : Fin R) : Fin R :=
  ⟨R - 1 - r.val, by omega⟩

/-- Double-insertion bin element selector (`main.tex:736-740`, Appendix `sec:doubleinsert`):
first insertion with `(h, H)` has priority; if bin `b` is empty after the first insertion, second
insertion selects the minimum under `(h', revRank ∘ H)`. -/
def pickBinElementDouble {α : Type*} [LinearOrder α] {B R : ℕ}
    (h h' : α → Fin B) (H : α → Fin R) (S : Finset α) (b : Fin B) : Option α :=
  match pickBinElement h H S b with
  | some s => some s
  | none => pickBinElement h' (revRank ∘ H) S b

/-- First-insertion priority for `pickBinElementDouble`. -/
theorem pickBinElementDouble_of_first_some {α : Type*} [LinearOrder α] {B R : ℕ}
    {h h' : α → Fin B} {H : α → Fin R} {S : Finset α} {b : Fin B} {s : α}
    (h1 : pickBinElement h H S b = some s) :
    pickBinElementDouble h h' H S b = some s := by
  simp [pickBinElementDouble, h1]

/-- Second-insertion fallback for `pickBinElementDouble` when the first insertion leaves bin `b`
empty. -/
theorem pickBinElementDouble_of_first_none {α : Type*} [LinearOrder α] {B R : ℕ}
    {h h' : α → Fin B} {H : α → Fin R} {S : Finset α} {b : Fin B}
    (h1 : pickBinElement h H S b = none) :
    pickBinElementDouble h h' H S b = pickBinElement h' (revRank ∘ H) S b := by
  simp [pickBinElementDouble, h1]

/-- Every element returned by `pickBinElementDouble` belongs to `S`. -/
theorem pickBinElementDouble_mem {α : Type*} [LinearOrder α] {B R : ℕ}
    {h h' : α → Fin B} {H : α → Fin R} {S : Finset α} {b : Fin B} {s : α}
    (hpick : pickBinElementDouble h h' H S b = some s) : s ∈ S := by
  unfold pickBinElementDouble at hpick
  cases h1 : pickBinElement h H S b with
  | some x =>
    rw [h1] at hpick
    exact (Option.some.inj hpick) ▸ (pickBinElement_eq_some_spec h1).2.1
  | none =>
    rw [h1] at hpick
    exact (pickBinElement_eq_some_spec hpick).2.1

/-- Build one participant's single-insertion `Shares` sub-table (`main.tex:307-314`): real share
for the bin winner, dummy random share for empty bins. -/
def buildSubtableSingle {α F : Type*} [LinearOrder α] {B R : ℕ}
    (h : α → Fin B) (H : α → Fin R) (shareOf : α → F)
    (dummy : Fin B → F) (S : Finset α) (b : Fin B) : F :=
  match pickBinElement h H S b with
  | some s => shareOf s
  | none => dummy b

/-- Evaluation of `buildSubtableSingle` when `pickBinElement` selects `some s`. -/
theorem buildSubtableSingle_of_some {α F : Type*} [LinearOrder α] {B R : ℕ}
    {h : α → Fin B} {H : α → Fin R} {shareOf : α → F} {dummy : Fin B → F}
    {S : Finset α} {b : Fin B} {s : α} (hpick : pickBinElement h H S b = some s) :
    buildSubtableSingle h H shareOf dummy S b = shareOf s := by
  simp [buildSubtableSingle, hpick]

/-- Evaluation of `buildSubtableSingle` matching the bin selector. -/
theorem buildSubtableSingle_eq_match {α F : Type*} [LinearOrder α] {B R : ℕ}
    (h : α → Fin B) (H : α → Fin R) (shareOf : α → F) (dummy : Fin B → F)
    (S : Finset α) (b : Fin B) :
    buildSubtableSingle h H shareOf dummy S b =
      match pickBinElement h H S b with | some s => shareOf s | none => dummy b := by
  rfl

/-- Build one participant's double-insertion `Shares` sub-table (`main.tex:736-740`): first
insertion `(h, H)`, second insertion `(h', revRank ∘ H)` into empty bins, then dummy fills. -/
def buildSubtableDouble {α F : Type*} [LinearOrder α] {B R : ℕ}
    (h h' : α → Fin B) (H : α → Fin R) (shareOf : α → F)
    (dummy : Fin B → F) (S : Finset α) (b : Fin B) : F :=
  match pickBinElementDouble h h' H S b with
  | some s => shareOf s
  | none => dummy b

/-- Evaluation of `buildSubtableDouble` when `pickBinElementDouble` selects `some s`. -/
theorem buildSubtableDouble_of_some {α F : Type*} [LinearOrder α] {B R : ℕ}
    {h h' : α → Fin B} {H : α → Fin R} {shareOf : α → F} {dummy : Fin B → F}
    {S : Finset α} {b : Fin B} {s : α} (hpick : pickBinElementDouble h h' H S b = some s) :
    buildSubtableDouble h h' H shareOf dummy S b = shareOf s := by
  simp [buildSubtableDouble, hpick]

/-- Evaluation of `buildSubtableDouble` matching the double-insertion selector. -/
theorem buildSubtableDouble_eq_match {α F : Type*} [LinearOrder α] {B R : ℕ}
    (h h' : α → Fin B) (H : α → Fin R) (shareOf : α → F) (dummy : Fin B → F)
    (S : Finset α) (b : Fin B) :
    buildSubtableDouble h h' H shareOf dummy S b =
      match pickBinElementDouble h h' H S b with | some s => shareOf s | none => dummy b := by
  rfl

/-- Aggregator's reconstruction predicate on a single bin `(y, x)` for a `t`-sized participant
coalition `T` (`main.tex:315`). -/
noncomputable def aggregatorValidCoalitionBin {F : Type*} [Field F] {N L B : ℕ}
    (params : Shamir.Params F (Fin N)) (tables : Fin N → Fin L → Fin B → F)
    (T : Finset (Fin N)) (y : Fin L) (x : Fin B) : Prop :=
  T.card = params.threshold + 1 ∧
    Shamir.reconstruct params T (fun i : T => tables i.1 y x) = 0

/-- Extract the zero-reconstruction equality from `aggregatorValidCoalitionBin`. -/
theorem aggregatorValidCoalitionBin_reconstruct {F : Type*} [Field F] {N L B : ℕ}
    {params : Shamir.Params F (Fin N)} {tables : Fin N → Fin L → Fin B → F}
    {T : Finset (Fin N)} {y : Fin L} {x : Fin B}
    (h : aggregatorValidCoalitionBin params tables T y x) :
    Shamir.reconstruct params T (fun i : T => tables i.1 y x) = 0 :=
  h.2

/-- Aggregator's Step-4 message to participant `i`: the set of `(y, x)` indexes participating in at
least one valid `t`-party reconstruction (`main.tex:316`). -/
noncomputable def aggregatorValidIndexes {F : Type*} [Field F] {N L B : ℕ}
    (params : Shamir.Params F (Fin N)) (tables : Fin N → Fin L → Fin B → F)
    (i : Fin N) : Finset (Fin L × Fin B) :=
  @Finset.filter (Fin L × Fin B)
    (fun p => ∃ T : Finset (Fin N), i ∈ T ∧ aggregatorValidCoalitionBin params tables T p.1 p.2)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `aggregatorValidIndexes`. -/
theorem mem_aggregatorValidIndexes_iff {F : Type*} [Field F] {N L B : ℕ}
    (params : Shamir.Params F (Fin N)) (tables : Fin N → Fin L → Fin B → F)
    (i : Fin N) (y : Fin L) (x : Fin B) :
    (y, x) ∈ aggregatorValidIndexes params tables i ↔
      ∃ T : Finset (Fin N), i ∈ T ∧ T.card = params.threshold + 1 ∧
        Shamir.reconstruct params T (fun j : T => tables j.1 y x) = 0 := by
  unfold aggregatorValidIndexes
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and, aggregatorValidCoalitionBin]

/-- Soundness of Aggregator reconstruction given common bin placement (`main.tex:277, 315-316`):
if a `t`-sized coalition `T` all place the same element `s` at bin `(y, x)` with zero-secret
Shamir shares, then the Aggregator reconstructs `0` on `T` and returns `(y, x)` to every `i ∈ T`. -/
theorem aggregator_reconstructs_of_common_placement {F : Type*} [Field F] {N L B : ℕ}
    (params : Shamir.Params F (Fin N)) (tables : Fin N → Fin L → Fin B → F)
    (coeffs : Shamir.Randomness params) (T : Finset (Fin N))
    (hT : T.card = params.threshold + 1) (y : Fin L) (x : Fin B)
    (hplace : ∀ i ∈ T, tables i y x = Shamir.share params coeffs 0 i) :
    aggregatorValidCoalitionBin params tables T y x ∧
      ∀ i ∈ T, (y, x) ∈ aggregatorValidIndexes params tables i := by
  have hval : aggregatorValidCoalitionBin params tables T y x := by
    refine ⟨hT, ?_⟩
    have hfun : (fun i : T => tables i.1 y x) =
        fun i : T => Shamir.share params coeffs 0 i.1 := by
      funext i
      exact hplace i.1 i.2
    rw [hfun]
    have hauth : Shamir.authorized params T := by
      change params.threshold + 1 ≤ T.card
      omega
    exact Shamir.reconstruct_share_eq_secret params coeffs 0 hauth
  refine ⟨hval, fun i hi => ?_⟩
  rw [mem_aggregatorValidIndexes_iff]
  exact ⟨T, hi, hval.1, hval.2⟩

end HashingTableSection

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

/-- Non-vacuity witness on intended parameters (`N = 3, t = 3`, prime field `ZMod 7`, non-empty
element sets `S_0, S_1, S_2`): `shamirParams` is inhabited, `overThresholdSet` is non-empty, and
common placement reconstructs `0`. -/
theorem defs_nonvacuity_witness :
    ∃ (q N t : ℕ) (_ : Fact q.Prime) (ht : 1 ≤ t) (htN : t ≤ N) (hNq : N < q)
      (S : Fin N → Finset (Fin 4)),
      N = 3 ∧ t = 3 ∧ (overThresholdSet t S).Nonempty ∧
        Shamir.authorized (shamirParams q N t ht htN hNq) Finset.univ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨7, 3, 3, inferInstance, by omega, by omega, by omega,
    fun _ => {0, 1}, rfl, rfl, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [mem_overThresholdSet_iff (by omega)]
    simp [elementMultiplicity]
  · rw [authorized_shamirParams_iff]
    simp

end Papers.arxiv_2510_12045
