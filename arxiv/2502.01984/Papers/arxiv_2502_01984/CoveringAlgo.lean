module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samin Riasat, Hessam Mahdavifar, "Efficient
   Covering Using Reed--Solomon Codes", arXiv:2502.01984 (v1), https://arxiv.org/abs/2502.01984v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01984.Defs

/-!
# Successive-Puncturing Covering Algorithms for Generalized Reed–Solomon Codes

This module formalizes Section III of Samin Riasat and Hessam Mahdavifar,
*"Efficient Covering Using Reed--Solomon Codes"*, `arXiv:2502.01984v1`, including:

* Prefix puncturing of Generalized Reed–Solomon (`GRS`) codes, the punctured distance
  inequality, the minimum-distance recurrence $d_{\min}(\mathcal{C}_{i+1}) =
  d_{\min}(\mathcal{C}_i) - 1$, and surjectivity of the $(d - 1)$-fold
  punctured rate-$1$ code.
* The abstract `GRSDecoder` interface together with concrete instances for exact interpolation,
  bounded-distance unique decoding ($\lfloor (d - 1) / 2 \rfloor$), and Guruswami–Sudan list
  decoding ($\tau_{\mathrm{GS}} = n - 1 - \lfloor \sqrt{(k - 1) n} \rfloor$).
* Algorithm 1 (`grsCover`), its correctness and covering-radius bound
  (`hammingDist_grsCover_le`), and the Guruswami–Sudan zero-puncture
  guarantee (`hammingDist_grsCover_le_guruswamiSudanRadius`).
* Algorithm 2 (`grsCoverBaseline`) and its covering-radius guarantee
  (`hammingDist_grsCoverBaseline_le`).
* The average puncture count `avgPunctureCount` and Conjecture 1 (`ConjecturePunctures`) as a
  named `Prop` predicate.

## Source correspondence

* `isit.tex`, `arXiv:2502.01984v1`:
  * `\label{alg:GRS-cover}`: `grsCoverLoop`, `grsCover`
  * `\label{eq:reduction}`: `hammingDist_prefixWord_le`
  * `\label{eq:dmin-reduction}`: `hammingMinDist_puncturedGRS_succ`
  * `\label{thm:grs-cover}`: `grsCover_isSome`, `grsCover_mem_grsCode`, `hammingDist_grsCover_le`
  * `\label{alg:trivial-cover}`: `grsCoverBaseline`, `hammingDist_grsCoverBaseline_le`
  * Section III-A: `guruswamiSudanRadius`, `guruswamiSudanListDecoder`,
    `hammingDist_grsCover_le_guruswamiSudanRadius`
  * `\label{conj:punctures}`: `punctureCount`, `avgPunctureCount`, `ConjecturePunctures`

## Formalization Notes

In `\label{alg:GRS-cover}`, the loop index is written `for i = 1, ..., d - 1` while the body
punctures at `n - i + 1` and slices `y[1..n - i]`, which executes only `d - 1` decoding attempts
(`0, ..., d - 2` punctures) instead of the `d` attempts (`i = 0, ..., d - 1` punctures) required by
the proof of `\label{thm:grs-cover}` ("for some $i < d$, since $d_{\min}(\mathcal{C}_i) = 1$ when
$i = d - 1$"). `grsCover` implements the `d`-iteration loop $i = 0, \dots, d - 1$; see
`Papers/arxiv_2502_01984/Errata.lean` and `README.md#formalization-notes` for a counterexample
on the $[2, 1, 2]_3$ Reed–Solomon code showing that the $(d - 1)$-iteration loop fails.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2502_01984

/-! ### Prefix puncturing of Generalized Reed–Solomon codes -/

section Puncturing

/-- Restrict a length-`n` vector to its first `n - i` coordinates, corresponding to puncturing
the last `i` coordinates. -/
def prefixWord {α : Type*} {n : ℕ} (y : Fin n → α) (i : ℕ) (hi : i ≤ n) : Fin (n - i) → α :=
  fun j ↦ y ⟨j.1, by omega⟩

/-- Restrict evaluation points `α : Fin n → F` to the first `n - i` coordinates. -/
def prefixPoint {F : Type*} {n : ℕ} (α : Fin n → F) (i : ℕ) (hi : i ≤ n) : Fin (n - i) → F :=
  prefixWord α i hi

/-- Restrict column multipliers `v : Fin n → Fˣ` to the first `n - i` coordinates. -/
def prefixMultiplier {F : Type*} [Field F] {n : ℕ} (v : Fin n → Fˣ) (i : ℕ) (hi : i ≤ n) :
    Fin (n - i) → Fˣ :=
  prefixWord v i hi

/-- Coordinate evaluation of `prefixWord`. -/
theorem prefixWord_apply {α : Type*} {n : ℕ} (y : Fin n → α) (i : ℕ) (hi : i ≤ n)
    (j : Fin (n - i)) : prefixWord y i hi j = y ⟨j.1, by omega⟩ := (rfl)

/-- Coordinate evaluation of `prefixPoint`. -/
theorem prefixPoint_apply {F : Type*} {n : ℕ} (α : Fin n → F) (i : ℕ) (hi : i ≤ n)
    (j : Fin (n - i)) : prefixPoint α i hi j = α ⟨j.1, by omega⟩ := (rfl)

/-- Coordinate evaluation of `prefixMultiplier`. -/
theorem prefixMultiplier_apply {F : Type*} [Field F] {n : ℕ} (v : Fin n → Fˣ) (i : ℕ)
    (hi : i ≤ n) (j : Fin (n - i)) : prefixMultiplier v i hi j = v ⟨j.1, by omega⟩ := (rfl)

/-- The `[n - i, k]` GRS code obtained by puncturing the last `i` coordinates of `grsCode α v k`. -/
def puncturedGRS {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (v : Fin n → Fˣ)
    (k i : ℕ) (hi : i ≤ n) : TauCeti.LinearCode F (Fin (n - i)) :=
  TauCeti.grsCode (prefixPoint α i hi) (prefixMultiplier v i hi) k

/-- Injectivity of `α` is preserved under prefix restriction. -/
theorem prefixPoint_injective {F : Type*} {n : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (i : ℕ) (hi : i ≤ n) : Function.Injective (prefixPoint α i hi) := by
  intro j₁ j₂ h
  have hinj := hα h
  exact Fin.ext (Fin.mk.inj hinj)

/-- Prefix restriction commutes with GRS polynomial encoding. -/
@[simp]
theorem prefixWord_grsEncode {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (v : Fin n → Fˣ)
    (k : ℕ) (f : Polynomial.degreeLT F k) (i : ℕ) (hi : i ≤ n) :
    prefixWord (grsEncode α v k f) i hi =
      grsEncode (prefixPoint α i hi) (prefixMultiplier v i hi) k f := by
  ext j
  simp [prefixWord, prefixPoint, prefixMultiplier]

/-- **Punctured Hamming distance inequality**: puncturing the last `i`
coordinates does not increase Hamming distance. -/
theorem hammingDist_prefixWord_le {α : Type*} [DecidableEq α] {n : ℕ} (y₁ y₂ : Fin n → α)
    (i : ℕ) (hi : i ≤ n) :
    hammingDist (prefixWord y₁ i hi) (prefixWord y₂ i hi) ≤ hammingDist y₁ y₂ := by
  unfold hammingDist
  refine Finset.card_le_card_of_injOn (fun j : Fin (n - i) ↦ (⟨j.1, by omega⟩ : Fin n)) ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hj.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (Fin.mk.inj h)

/-- Hamming distance on `Fin n` exceeds the prefix Hamming distance on `Fin (n - i)` by at most
the number `i` of punctured coordinates. -/
theorem hammingDist_le_hammingDist_prefixWord_add {α : Type*} [DecidableEq α] {n : ℕ}
    (y₁ y₂ : Fin n → α) (i : ℕ) (hi : i ≤ n) :
    hammingDist y₁ y₂ ≤ hammingDist (prefixWord y₁ i hi) (prefixWord y₂ i hi) + i := by
  unfold hammingDist
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun m : Fin n ↦ y₁ m ≠ y₂ m) (fun m : Fin n ↦ m.1 < n - i)
  have hpref :
      ((Finset.univ.filter fun m : Fin n ↦ y₁ m ≠ y₂ m).filter fun m : Fin n ↦ m.1 < n - i).card =
      (Finset.univ.filter fun j : Fin (n - i) ↦
        prefixWord y₁ i hi j ≠ prefixWord y₂ i hi j).card := by
    refine Finset.card_bij (fun m hm ↦ (⟨m.1, (Finset.mem_filter.mp hm).2⟩ : Fin (n - i)))
      ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm.1).2⟩
    · intro m₁ _ m₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, j.2⟩, rfl⟩
  have htail :
      ((Finset.univ.filter fun m : Fin n ↦ y₁ m ≠ y₂ m).filter fun m : Fin n ↦ ¬ m.1 < n - i).card ≤
      i := by
    calc
      ((Finset.univ.filter fun m : Fin n ↦ y₁ m ≠ y₂ m).filter fun m : Fin n ↦ ¬ m.1 < n - i).card
        ≤ (Finset.univ.filter fun m : Fin n ↦ ¬ m.1 < n - i).card := by
          refine Finset.card_le_card fun m hm ↦ ?_
          rw [Finset.mem_filter] at hm ⊢
          exact ⟨Finset.mem_univ _, hm.2⟩
      _ = i := by
          have hbij :
              (Finset.univ.filter fun m : Fin n ↦ ¬ m.1 < n - i).card =
              (Finset.univ : Finset (Fin i)).card := by
            refine Finset.card_bij (fun m hm ↦
              (⟨m.1 - (n - i), by have := (Finset.mem_filter.mp hm).2; omega⟩ : Fin i)) ?_ ?_ ?_
            · intro _ _
              exact Finset.mem_univ _
            · intro m₁ hm₁ m₂ hm₂ h
              have h1 := (Finset.mem_filter.mp hm₁).2
              have h2 := (Finset.mem_filter.mp hm₂).2
              have hsub : m₁.1 - (n - i) = m₂.1 - (n - i) := Fin.mk.inj h
              exact Fin.ext (by omega)
            · intro r _
              have hr : r.1 < i := r.2
              refine ⟨⟨n - i + r.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, show ¬ (n - i + r.1) < n - i by omega⟩,
                ?_⟩
              ext
              simp
          rw [hbij, Finset.card_univ, Fintype.card_fin]
  omega

/-- Minimum Hamming distance of the `i`-fold punctured GRS code (`1 ≤ k ≤ n - i`). -/
theorem hammingMinDist_puncturedGRS_eq {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k i : ℕ} (hk1 : 1 ≤ k) (hik : i + k ≤ n) :
    (puncturedGRS α v k i (by omega) : Set (Fin (n - i) → F)).hammingMinDist =
      grsMinDist (n - i) k := by
  have hk_sub : k ≤ Fintype.card (Fin (n - i)) := by
    rw [Fintype.card_fin]
    omega
  have h := hammingMinDist_grsCode_eq (prefixPoint_injective hα i (by omega))
    (prefixMultiplier v i (by omega)) hk1 hk_sub
  rwa [Fintype.card_fin] at h

/-- **Minimum-distance reduction**: puncturing one coordinate
reduces the minimum Hamming distance by `1`. -/
theorem hammingMinDist_puncturedGRS_succ {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k i : ℕ} (hk1 : 1 ≤ k) (hik : i + 1 + k ≤ n) :
    (puncturedGRS α v k (i + 1) (by omega) : Set (Fin (n - (i + 1)) → F)).hammingMinDist =
      (puncturedGRS α v k i (by omega) : Set (Fin (n - i) → F)).hammingMinDist - 1 := by
  rw [hammingMinDist_puncturedGRS_eq hα v hk1 hik,
    hammingMinDist_puncturedGRS_eq hα v hk1 (by omega), grsMinDist_def, grsMinDist_def]
  omega

/-- After `d - 1 = n - k` punctures, the punctured GRS code has rate `1` and fills the entire
ambient space `Fin (n - (n - k)) → F`. -/
theorem puncturedGRS_eq_top_at_coveringRadius {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ) {k : ℕ} (hk : k ≤ n) :
    puncturedGRS α v k (n - k) (Nat.sub_le n k) = ⊤ := by
  have hcard : Fintype.card (Fin (n - (n - k))) ≤ k := by
    rw [Fintype.card_fin]
    omega
  exact TauCeti.grsCode_eq_top_of_card_le (prefixPoint_injective hα (n - k) (Nat.sub_le n k))
    (prefixMultiplier v (n - k) (Nat.sub_le n k)) hcard

/-- Every prefix vector of length `n - (n - k) = k` is the exact GRS encoding of a unique message
polynomial in `Polynomial.degreeLT F k`. -/
theorem exists_grsEncode_prefixWord_eq {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k : ℕ} (hk : k ≤ n) (y : Fin n → F) :
    ∃ f : Polynomial.degreeLT F k,
      grsEncode (prefixPoint α (n - k) (Nat.sub_le n k))
        (prefixMultiplier v (n - k) (Nat.sub_le n k)) k f =
      prefixWord y (n - k) (Nat.sub_le n k) := by
  have hmem : prefixWord y (n - k) (Nat.sub_le n k) ∈
      puncturedGRS α v k (n - k) (Nat.sub_le n k) := by
    rw [puncturedGRS_eq_top_at_coveringRadius hα v hk]
    trivial
  obtain ⟨f, hf, hfeq⟩ := TauCeti.mem_grsCode.mp hmem
  refine ⟨⟨f, hf⟩, ?_⟩
  ext j
  simpa [grsEncode_apply] using hfeq j

end Puncturing

/-! ### Abstract GRS decoder interface and concrete decoders (BW, GS, interpolation) -/

section Decoders

/-- An off-the-shelf GRS decoder `GRSdecode` parameterized by a decoding radius `radius m k ≤ m - k`
for `[m, k]` GRS codes (`1 ≤ k ≤ m`):
* `sound`: any returned message polynomial `f` encodes to a codeword within `radius m k` of `y`;
* `complete`: whenever a codeword within `radius m k` of `y` exists (in particular, at `m = k`
  where `radius k k = 0` and every vector is a codeword), decoding succeeds. -/
structure GRSDecoder (F : Type*) [Field F] [DecidableEq F] where
  /-- Decoding radius $\tau(m, k)$ on an $[m, k]$ GRS code. -/
  radius : ℕ → ℕ → ℕ
  /-- The decoding radius never exceeds the covering radius $m - k = d - 1$. -/
  radius_le_sub : ∀ {m k : ℕ}, 1 ≤ k → k ≤ m → radius m k ≤ m - k
  /-- Attempt to decode `y : Fin m → F` in `grsCode α v k`. -/
  decode : ∀ {m : ℕ}, (Fin m → F) → (Fin m → Fˣ) → (k : ℕ) → (Fin m → F) →
    Option (Polynomial.degreeLT F k)
  /-- Soundness: every returned polynomial `f` has
  `hammingDist y (grsEncode α v k f) ≤ radius m k`. -/
  sound : ∀ {m k : ℕ} {α : Fin m → F} {v : Fin m → Fˣ} {y : Fin m → F}
    {f : Polynomial.degreeLT F k},
    decode α v k y = some f → hammingDist y (grsEncode α v k f) ≤ radius m k
  /-- Completeness within `radius m k`. -/
  complete : ∀ {m k : ℕ} {α : Fin m → F} {v : Fin m → Fˣ} {y : Fin m → F},
    1 ≤ k → k ≤ m → Function.Injective α →
    (∃ f : Polynomial.degreeLT F k, hammingDist y (grsEncode α v k f) ≤ radius m k) →
    (decode α v k y).isSome

/-- Exact interpolation / erasure decoder (`radius = 0`), succeeding iff `y` lies in the GRS code
(and in particular always succeeding once $m = k$ after $d - 1$ punctures). -/
def exactInterpolationDecoder (F : Type*) [Field F] [DecidableEq F] : GRSDecoder F where
  radius _ _ := 0
  radius_le_sub _ _ := Nat.zero_le _
  decode α v k y := by
    classical
    exact if h : ∃ f : Polynomial.degreeLT F k, grsEncode α v k f = y then some h.choose else none
  sound h := by
    classical
    split_ifs at h with hex
    obtain ⟨rfl⟩ := Option.some.inj h
    rw [hex.choose_spec, hammingDist_self]
  complete _ _ _ hex := by
    classical
    obtain ⟨f, hf⟩ := hex
    have heq : grsEncode _ _ _ f = _ := (hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hf)).symm
    have hex' : ∃ g : Polynomial.degreeLT F _, grsEncode _ _ _ g = _ := ⟨f, heq⟩
    simp [hex']

/-- Bounded-distance unique decoding radius
$\lfloor (d - 1) / 2 \rfloor = \lfloor (m - k) / 2 \rfloor$. -/
def boundedDistanceRadius (m k : ℕ) : ℕ :=
  (m - k) / 2

/-- Definitional expansion of `boundedDistanceRadius`. -/
theorem boundedDistanceRadius_def (m k : ℕ) :
    boundedDistanceRadius m k = (m - k) / 2 := (rfl)

/-- Bounded-distance unique GRS decoder (such as Berlekamp–Welch) with radius
$\lfloor (d - 1) / 2 \rfloor$. -/
def boundedDistanceDecoder (F : Type*) [Field F] [DecidableEq F] : GRSDecoder F where
  radius := boundedDistanceRadius
  radius_le_sub _ _ := Nat.div_le_self _ 2
  decode {m} α v k y := by
    classical
    exact if h : ∃ f : Polynomial.degreeLT F k,
        hammingDist y (grsEncode α v k f) ≤ boundedDistanceRadius m k then
      some h.choose
    else
      none
  sound h := by
    classical
    split_ifs at h with hex
    obtain ⟨rfl⟩ := Option.some.inj h
    exact hex.choose_spec
  complete _ _ _ hex := by
    classical
    simp [hex]

/-- Definitional expansion of `(boundedDistanceDecoder F).decode`. -/
theorem boundedDistanceDecoder_decode (F : Type*) [Field F] [DecidableEq F] {m : ℕ}
    (α : Fin m → F) (v : Fin m → Fˣ) (k : ℕ) (y : Fin m → F) :
    (boundedDistanceDecoder F).decode α v k y =
      by
        classical
        exact if h : ∃ f : Polynomial.degreeLT F k,
            hammingDist y (grsEncode α v k f) ≤ boundedDistanceRadius m k then
          some h.choose
        else
          none := (rfl)

/-- **Guruswami–Sudan list-decoding radius** (Section III-A):
$$\tau_{\mathrm{GS}}(n, k) := n - 1 - \lfloor \sqrt{(k - 1) n} \rfloor.$$ -/
def guruswamiSudanRadius (n k : ℕ) : ℕ :=
  n - 1 - Nat.sqrt ((k - 1) * n)

/-- Definitional expansion of `guruswamiSudanRadius`. -/
theorem guruswamiSudanRadius_def (n k : ℕ) :
    guruswamiSudanRadius n k = n - 1 - Nat.sqrt ((k - 1) * n) := (rfl)

/-- For $1 \le k \le n$, the Guruswami–Sudan radius never exceeds the covering radius
$n - k = d - 1$. -/
theorem guruswamiSudanRadius_le_sub {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    guruswamiSudanRadius n k ≤ n - k := by
  rw [guruswamiSudanRadius_def]
  have hsq : k - 1 ≤ Nat.sqrt ((k - 1) * n) := by
    rw [Nat.le_sqrt]
    exact Nat.mul_le_mul_left (k - 1) (by omega)
  omega

/-- For $1 \le k \le n$, the Guruswami–Sudan radius is at least the bounded-distance unique
decoding radius $\lfloor (n - k) / 2 \rfloor$. -/
theorem boundedDistanceRadius_le_guruswamiSudanRadius {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    boundedDistanceRadius n k ≤ guruswamiSudanRadius n k := by
  rw [boundedDistanceRadius, guruswamiSudanRadius_def]
  have hsqrt_le : Nat.sqrt ((k - 1) * n) ≤ (n + k - 1) / 2 := by
    by_contra hlt
    push Not at hlt
    have hsucc : (n + k - 1) / 2 + 1 ≤ Nat.sqrt ((k - 1) * n) := Nat.succ_le_of_lt hlt
    have hmul : ((n + k - 1) / 2 + 1) * ((n + k - 1) / 2 + 1) ≤
        Nat.sqrt ((k - 1) * n) * Nat.sqrt ((k - 1) * n) :=
      Nat.mul_self_le_mul_self hsucc
    have hsq := Nat.sqrt_le ((k - 1) * n)
    have hksub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hdiv : 2 * ((n + k - 1) / 2 + 1) ≥ n + k := by omega
    have hquad : 4 * ((k - 1) * n) <
        (2 * ((n + k - 1) / 2 + 1)) * (2 * ((n + k - 1) / 2 + 1)) := by
      nlinarith
    linarith
  omega

/-- Guruswami–Sudan list-decoding based GRS decoder (Section III-A) with decoding radius
$\tau_{\mathrm{GS}}(m, k) = m - 1 - \lfloor \sqrt{(k - 1) m} \rfloor$. -/
def guruswamiSudanListDecoder (F : Type*) [Field F] [DecidableEq F] : GRSDecoder F where
  radius := guruswamiSudanRadius
  radius_le_sub hk1 hk := guruswamiSudanRadius_le_sub hk1 hk
  decode {m} α v k y := by
    classical
    exact if h : ∃ f : Polynomial.degreeLT F k,
        hammingDist y (grsEncode α v k f) ≤ guruswamiSudanRadius m k then
      some h.choose
    else
      none
  sound h := by
    classical
    split_ifs at h with hex
    obtain ⟨rfl⟩ := Option.some.inj h
    exact hex.choose_spec
  complete _ _ _ hex := by
    classical
    simp [hex]

end Decoders

/-! ### Algorithm 1, Theorem 1,
and Algorithm 2 -/

section Algorithms

/-- Bounded-fuel loop executing successive prefix puncturing from `i` punctures up to `n - k`
punctures, returning `some (p, c)` where `p` is the number of punctures performed and
`c = grsEncode α v k f` is the re-encoded codeword in `grsCode α v k`. -/
def grsCoverLoop {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) (y : Fin n → F) :
    ℕ → ℕ → Option (ℕ × (Fin n → F))
  | _, 0 => none
  | i, fuel + 1 =>
    if hi : i ≤ n then
      match dec.decode (prefixPoint α i hi) (prefixMultiplier v i hi) k (prefixWord y i hi) with
      | some f => some (i, grsEncode α v k f)
      | none => grsCoverLoop dec α v k y (i + 1) fuel
    else
      none

/-- Base step (`0` remaining fuel) of `grsCoverLoop`. -/
theorem grsCoverLoop_zero {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) (y : Fin n → F) (i : ℕ) :
    grsCoverLoop dec α v k y i 0 = none := (rfl)

/-- Recursive step (`fuel + 1`) of `grsCoverLoop`. -/
theorem grsCoverLoop_succ {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) (y : Fin n → F) (i fuel : ℕ) :
    grsCoverLoop dec α v k y i (fuel + 1) =
      if hi : i ≤ n then
        match dec.decode (prefixPoint α i hi) (prefixMultiplier v i hi) k (prefixWord y i hi) with
        | some f => some (i, grsEncode α v k f)
        | none => grsCoverLoop dec α v k y (i + 1) fuel
      else
        none := (rfl)

/-- **Algorithm 1 (`\label{alg:GRS-cover}`, `GRScover`)**: iteratively attempts `dec` on the
`i`-fold punctured GRS code for $i = 0, 1, \dots, d - 1$ ($d - 1 = n - k$) and re-encodes the
first successful message polynomial into `grsCode α v k`. -/
def grsCover {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) (y : Fin n → F) : Option (Fin n → F) :=
  (grsCoverLoop dec α v k y 0 (n - k + 1)).map Prod.snd

/-- The number of punctures $P(\mathcal{C}, y) \in \{0, \dots, d - 1\}$ performed before
`grsCover` succeeds. -/
def punctureCount {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) (y : Fin n → F) : ℕ :=
  ((grsCoverLoop dec α v k y 0 (n - k + 1)).map Prod.fst).getD (n - k)

/-- Loop invariant for `grsCoverLoop`: starting from `i` with `i + fuel = n - k + 1`, the loop
terminates with `some (p, c)` where `i ≤ p ≤ n - k`, `c ∈ grsCode α v k`, and
`hammingDist y c ≤ dec.radius (n - p) k + p ≤ n - k`. -/
theorem grsCoverLoop_spec {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → F) :
    ∀ (fuel i : ℕ), i ≤ n - k → i + fuel = n - k + 1 →
      ∃ p c, grsCoverLoop dec α v k y i fuel = some (p, c) ∧
        i ≤ p ∧ p ≤ n - k ∧
        c ∈ TauCeti.grsCode α v k ∧
        hammingDist y c ≤ dec.radius (n - p) k + p ∧
        hammingDist y c ≤ n - k
  | 0, i, hink, hsum => by omega
  | fuel + 1, i, hink, hsum => by
    have hi : i ≤ n := Nat.le_trans hink (Nat.sub_le n k)
    unfold grsCoverLoop
    rw [dite_eq_left]
    swap
    · exact hi
    cases hdec :
        dec.decode (prefixPoint α i hi) (prefixMultiplier v i hi) k (prefixWord y i hi) with
    | some f =>
      have hsound := dec.sound hdec
      rw [← prefixWord_grsEncode] at hsound
      have hdist : hammingDist y (grsEncode α v k f) ≤ dec.radius (n - i) k + i :=
        (hammingDist_le_hammingDist_prefixWord_add y (grsEncode α v k f) i hi).trans
          (Nat.add_le_add_right hsound i)
      have hrad : dec.radius (n - i) k ≤ (n - i) - k := dec.radius_le_sub hk1 (by omega)
      have hc : grsEncode α v k f ∈ TauCeti.grsCode α v k := by
        rw [← range_grsEncode_eq_grsCode]
        exact LinearMap.mem_range_self _ f
      exact ⟨i, grsEncode α v k f, rfl, le_rfl, hink, hc, hdist, by omega⟩
    | none =>
      rcases eq_or_lt_of_le hink with rfl | hilt
      · obtain ⟨f, hf⟩ := exists_grsEncode_prefixWord_eq hα v hk y
        have hk_sub : k ≤ n - (n - k) := by omega
        have hcomp := dec.complete hk1 hk_sub (prefixPoint_injective hα (n - k) hi)
          ⟨f, by rw [hf, hammingDist_self]; exact Nat.zero_le _⟩
        rw [hdec] at hcomp
        simp at hcomp
      · obtain ⟨p, c, hloop, hip, hpnk, hc, hdist1, hdist2⟩ :=
          grsCoverLoop_spec dec hα v hk1 hk y fuel (i + 1) (by omega) (by omega)
        exact ⟨p, c, hloop, by omega, hpnk, hc, hdist1, hdist2⟩

/-- **Theorem 1 (`\label{thm:grs-cover}`, termination)**: for every `[n, k, d]_q` GRS code
(`1 ≤ k ≤ n`) and every `y : Fin n → F`, `grsCover` succeeds in at most `d - 1` punctures. -/
theorem grsCover_isSome {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → F) :
    (grsCover dec α v k y).isSome := by
  obtain ⟨p, c, hloop, _⟩ :=
    grsCoverLoop_spec dec hα v hk1 hk y (n - k + 1) 0 (Nat.zero_le _) (by omega)
  simp [grsCover, hloop]

/-- Every vector returned by `grsCover` is a codeword of `TauCeti.grsCode α v k`. -/
theorem grsCover_mem_grsCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → F)
    {c : Fin n → F} (hc : grsCover dec α v k y = some c) :
    c ∈ TauCeti.grsCode α v k := by
  obtain ⟨p, c', hloop, _, _, hc', _⟩ :=
    grsCoverLoop_spec dec hα v hk1 hk y (n - k + 1) 0 (Nat.zero_le _) (by omega)
  simp only [grsCover, hloop, Option.map_some, Option.some.injEq] at hc
  exact hc ▸ hc'

/-- **Theorem 1 (`\label{thm:grs-cover}`, covering guarantee)**: for every `[n, k, d]_q` GRS code
(`1 ≤ k ≤ n`) and every `y : Fin n → F`, the codeword `c` returned by `grsCover` satisfies
`hammingDist y c ≤ d - 1 = n - k`. -/
theorem hammingDist_grsCover_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → F)
    {c : Fin n → F} (hc : grsCover dec α v k y = some c) :
    hammingDist y c ≤ grsMinDist n k - 1 := by
  obtain ⟨p, c', hloop, _, _, _, _, hdist⟩ :=
    grsCoverLoop_spec dec hα v hk1 hk y (n - k + 1) 0 (Nat.zero_le _) (by omega)
  simp only [grsCover, hloop, Option.map_some, Option.some.injEq] at hc
  rw [← hc, grsMinDist_def]
  omega

/-- Fine-grained distance bound in terms of the actual puncture count `punctureCount` and the
decoder radius at length `n - punctureCount`. -/
theorem hammingDist_grsCover_le_radius_add_punctureCount {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (dec : GRSDecoder F) {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → F)
    {c : Fin n → F} (hc : grsCover dec α v k y = some c) :
    hammingDist y c ≤
      dec.radius (n - punctureCount dec α v k y) k + punctureCount dec α v k y := by
  obtain ⟨p, c', hloop, _, _, _, hdist, _⟩ :=
    grsCoverLoop_spec dec hα v hk1 hk y (n - k + 1) 0 (Nat.zero_le _) (by omega)
  have hp : punctureCount dec α v k y = p := by
    simp [punctureCount, hloop]
  simp only [grsCover, hloop, Option.map_some, Option.some.injEq] at hc
  rw [← hc, hp]
  exact hdist

/-- **Section III-A (Guruswami–Sudan list-decoding improvement)**: if `y` lies within distance
$\tau_{\mathrm{GS}}(n, k)$ of some codeword in `grsCode α v k`, then `grsCover` with the
Guruswami–Sudan list decoder succeeds with `0` punctures and returns a codeword `c` with
`hammingDist y c ≤ guruswamiSudanRadius n k`. -/
theorem hammingDist_grsCover_le_guruswamiSudanRadius {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → F)
    (hex : ∃ c₀ ∈ TauCeti.grsCode α v k, hammingDist y c₀ ≤ guruswamiSudanRadius n k) :
    punctureCount (guruswamiSudanListDecoder F) α v k y = 0 ∧
      ∀ {c : Fin n → F},
        grsCover (guruswamiSudanListDecoder F) α v k y = some c →
          hammingDist y c ≤ guruswamiSudanRadius n k := by
  obtain ⟨c₀, hc₀, hdist₀⟩ := hex
  obtain ⟨f₀, hf₀, hf₀eq⟩ := TauCeti.mem_grsCode.mp hc₀
  have hc₀_eq : c₀ = grsEncode α v k ⟨f₀, hf₀⟩ := by
    ext i
    rw [grsEncode_apply]
    exact (hf₀eq i).symm
  subst hc₀_eq
  have hdist_pref :
      hammingDist (prefixWord y 0 (Nat.zero_le n))
        (grsEncode (prefixPoint α 0 (Nat.zero_le n)) (prefixMultiplier v 0 (Nat.zero_le n)) k
          ⟨f₀, hf₀⟩) ≤
      (guruswamiSudanListDecoder F).radius (n - 0) k := by
    rw [← prefixWord_grsEncode]
    exact (hammingDist_prefixWord_le y (grsEncode α v k ⟨f₀, hf₀⟩) 0 (Nat.zero_le n)).trans hdist₀
  have hcomp := (guruswamiSudanListDecoder F).complete hk1 hk hα ⟨⟨f₀, hf₀⟩, hdist_pref⟩
  obtain ⟨f, hdec⟩ := Option.isSome_iff_exists.mp hcomp
  change (guruswamiSudanListDecoder F).decode (prefixPoint α 0 (Nat.zero_le n))
    (prefixMultiplier v 0 (Nat.zero_le n)) k (prefixWord y 0 (Nat.zero_le n)) = some f at hdec
  have hloop : grsCoverLoop (guruswamiSudanListDecoder F) α v k y 0 (n - k + 1) =
      some (0, grsEncode α v k f) := by
    unfold grsCoverLoop
    rw [dite_eq_left]
    swap
    · exact Nat.zero_le n
    rw [hdec]
  refine ⟨by simp [punctureCount, hloop], ?_⟩
  intro c hc
  simp only [grsCover, hloop, Option.map_some, Option.some.injEq] at hc
  have hsound := (guruswamiSudanListDecoder F).sound hdec
  rw [← prefixWord_grsEncode] at hsound
  have hfull := (hammingDist_le_hammingDist_prefixWord_add y (grsEncode α v k f) 0
    (Nat.zero_le n)).trans (Nat.add_le_add_right hsound 0)
  rw [← hc]
  exact hfull

/-- **Algorithm 2 (`\label{alg:trivial-cover}`, `GRScover_bl`)**: baseline covering algorithm that
immediately punctures the last $d - 1 = n - k$ coordinates, decodes in the resulting rate-$1$
code, and re-encodes into `grsCode α v k`. -/
def grsCoverBaseline {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) (y : Fin n → F) : Option (Fin n → F) :=
  (dec.decode (prefixPoint α (n - k) (Nat.sub_le n k))
      (prefixMultiplier v (n - k) (Nat.sub_le n k)) k
      (prefixWord y (n - k) (Nat.sub_le n k))).map
    (grsEncode α v k)

/-- `grsCoverBaseline` succeeds on every input `y` for any `[n, k, d]_q` GRS code (`1 ≤ k ≤ n`). -/
theorem grsCoverBaseline_isSome {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (dec : GRSDecoder F)
    {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → F) :
    (grsCoverBaseline dec α v k y).isSome := by
  obtain ⟨f, hf⟩ := exists_grsEncode_prefixWord_eq hα v hk y
  have hk_sub : k ≤ n - (n - k) := by omega
  have hcomp := dec.complete hk1 hk_sub
    (prefixPoint_injective hα (n - k) (Nat.sub_le n k))
    ⟨f, by rw [hf, hammingDist_self]; exact Nat.zero_le _⟩
  simp [grsCoverBaseline, hcomp]

/-- `grsCoverBaseline` returns a codeword in `TauCeti.grsCode α v k` at distance at most
`d - 1 = n - k` from `y`. -/
theorem hammingDist_grsCoverBaseline_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (dec : GRSDecoder F) {α : Fin n → F} (v : Fin n → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (y : Fin n → F)
    {c : Fin n → F} (hc : grsCoverBaseline dec α v k y = some c) :
    c ∈ TauCeti.grsCode α v k ∧ hammingDist y c ≤ grsMinDist n k - 1 := by
  simp only [grsCoverBaseline, Option.map_eq_some_iff] at hc
  obtain ⟨f, hdec, rfl⟩ := hc
  have hsound := dec.sound hdec
  rw [← prefixWord_grsEncode] at hsound
  have hk_sub : k ≤ n - (n - k) := by omega
  have hrad : dec.radius (n - (n - k)) k ≤ (n - (n - k)) - k := dec.radius_le_sub hk1 hk_sub
  have hdist := (hammingDist_le_hammingDist_prefixWord_add y (grsEncode α v k f) (n - k)
    (Nat.sub_le n k)).trans (Nat.add_le_add_right hsound (n - k))
  have hcC : grsEncode α v k f ∈ TauCeti.grsCode α v k := by
    rw [← range_grsEncode_eq_grsCode]
    exact LinearMap.mem_range_self _ f
  refine ⟨hcC, ?_⟩
  rw [grsMinDist_def]
  omega

end Algorithms

/-! ### Conjecture 1: Average Number of Punctures -/

section Conjecture

/-- Uniform average number of punctures $\mathbb{E}_{y \in \mathbb{F}_q^n}[P(\mathcal{C}, y)]$
required by `grsCover` on an `[n, k, d]_q` GRS code. -/
def avgPunctureCount {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (dec : GRSDecoder F) (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) : ℝ :=
  (∑ y : Fin n → F, (punctureCount dec α v k y : ℝ)) / (Fintype.card F : ℝ) ^ n

/-- **Conjecture 1**: there exist positive constants $c_1, c_2 < 1$
such that for every $[n, k, d]_q$ GRS code ($1 \le k < n$), the uniform average number of
punctures required by `grsCover` is strictly less than $c_1 (d - 1)$ when using a unique decoder
and strictly less than $c_2$ when using the Guruswami–Sudan list decoder. -/
def ConjecturePunctures : Prop :=
  (∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ), 1 ≤ k → k < n →
      ∀ (α : Fin n → F) (v : Fin n → Fˣ), Function.Injective α →
        avgPunctureCount (boundedDistanceDecoder F) α v k <
          c₁ * ((grsMinDist n k - 1 : ℕ) : ℝ)) ∧
  (∃ c₂ : ℝ, 0 < c₂ ∧ c₂ < 1 ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ), 1 ≤ k → k < n →
      ∀ (α : Fin n → F) (v : Fin n → Fˣ), Function.Injective α →
        avgPunctureCount (guruswamiSudanListDecoder F) α v k < c₂)

end Conjecture

end Papers.arxiv_2502_01984
