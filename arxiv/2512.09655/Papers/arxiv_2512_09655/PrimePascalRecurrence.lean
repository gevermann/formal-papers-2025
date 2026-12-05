module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Binary and Non-Binary
   Self-Dual Sequences and Maximum Period Single-Track Gray Codes", arXiv:2512.09655 (v3),
   https://arxiv.org/abs/2512.09655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09655.NonBinarySelfDual

/-!
# Prime-$p$ Pascal's Triangle Construction of Non-Binary Self-Dual Sequences

This module formalizes the general prime-$p$ Pascal's triangle recursive construction of non-binary
self-dual sequences and the explicit $m = 5$ construction (Equation (1)) from Section IV of
Tuvi Etzion, *"Binary and Non-Binary Self-Dual Sequences and Maximum Period Single-Track Gray
Codes"* (`arXiv:2512.09655v3`, `ISIT_SD_Arxiv.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_09655.diffD_iterate_pow_prime`: general prime-$p$ Freshman's dream
  $\mathbf{D}^{p^m} = \mathbf{E}^{p^m} - \mathbf{1}$ over $\mathbb{Z}_p$ for every prime $p$ and
  $m \in \mathbb{N}$.
- `Papers.arxiv_2512_09655.pascalSdsV`, `Papers.arxiv_2512_09655.pascalSdsV_apply`,
  `Papers.arxiv_2512_09655.pascalSdsLift`, `Papers.arxiv_2512_09655.isMCcrWord_pascalSdsLift`,
  `Papers.arxiv_2512_09655.isPrimitiveCanonicalSds_pascalSdsLift_pow_prime`: general prime-$p$
  Pascal's triangle recursive construction of period-$p^{n+1}$ self-dual sequences.
- `Papers.arxiv_2512_09655.pascalStep`, `Papers.arxiv_2512_09655.pascalStepZero`,
  `Papers.arxiv_2512_09655.blockDiff_pascalSdsLift`,
  `Papers.arxiv_2512_09655.blockDiff_pascalSdsV`,
  `Papers.arxiv_2512_09655.blockDiff_iterate_pascalSdsLift`,
  `Papers.arxiv_2512_09655.pascalSdsV_base_eq_mCcrExtend`,
  `Papers.arxiv_2512_09655.blockDiff_iterate_pascalSdsLift_eq_mCcrExtend`,
  `Papers.arxiv_2512_09655.diffD_iterate_pred_pow_prime_pascalSdsLift`: $(p-1)$-step difference
  inversion recovering periodic repetitions of `mCcrExtend (W (p - 1))`.
- `Papers.arxiv_2512_09655.pascalSdsV_injective`,
  `Papers.arxiv_2512_09655.pascalSdsLift_injective`,
  `Papers.arxiv_2512_09655.existsUnique_pascalSdsLift_of_isMCcrWord`,
  `Papers.arxiv_2512_09655.exists_pascalSdsLift_zero_start_necklace_of_isMCcrWord`,
  `Papers.arxiv_2512_09655.necklace_mk_pascalSdsLift_injective`,
  `Papers.arxiv_2512_09655.necklace_mk_pascalSdsLift_pow_prime_injective`: word-level
  bijectivity onto `IsMCcrWord p`, zero-start necklace surjectivity, and cyclic-equivalence
  uniqueness for prime-$p$ recursive lifts.
- `Papers.arxiv_2512_09655.fiveBlockWord`, `Papers.arxiv_2512_09655.fiveBlockWord_apply`,
  `Papers.arxiv_2512_09655.z5SdsV`, `Papers.arxiv_2512_09655.z5SdsV_eq_pascalSdsV`,
  `Papers.arxiv_2512_09655.z5SdsLift`, `Papers.arxiv_2512_09655.blockDiff_four_z5SdsLift`,
  `Papers.arxiv_2512_09655.blockDiff_four_z5SdsLift_eq_mCcrExtend`: explicit $m = 5$
  construction, equivalence with `pascalSdsV`, and $4$-step difference inversion.

## Source correspondence

- Section IV of `ISIT_SD_Arxiv.tex` (prime-$p$ Pascal generalization and Equation (1), $m = 5$):
  `diffD_iterate_pow_prime`, `pascalSdsV`, `pascalSdsLift`,
  `isMCcrWord_pascalSdsLift`, `isPrimitiveCanonicalSds_pascalSdsLift_pow_prime`,
  `blockDiff_iterate_pascalSdsLift`, `pascalSdsV_base_eq_mCcrExtend`,
  `blockDiff_iterate_pascalSdsLift_eq_mCcrExtend`, `diffD_iterate_pred_pow_prime_pascalSdsLift`,
  `pascalSdsLift_injective`, `exists_pascalSdsLift_zero_start_necklace_of_isMCcrWord`,
  `necklace_mk_pascalSdsLift_pow_prime_injective`, `z5SdsV`, `z5SdsV_eq_pascalSdsV`, `z5SdsLift`,
  `blockDiff_four_z5SdsLift`, `blockDiff_four_z5SdsLift_eq_mCcrExtend`.
-/

public section

namespace Papers.arxiv_2512_09655

open Finset
open scoped Necklace

/-! ### 1. General prime-$p$ Freshman's dream for $\mathbf{D} = \mathbf{E} - \mathbf{1}$ -/

section PrimeFreshmanDream

private lemma shiftE_iterate_sum_smul {p k : ℕ} (d : ℕ) (S : Finset ℕ) (c : ℕ → ZMod p)
    (f : ℕ → Fin k → ZMod p) :
    (shiftE^[d]) (∑ j ∈ S, c j • f j) = ∑ j ∈ S, c j • (shiftE^[d]) (f j) := by
  ext i
  simp only [shiftE_iterate_apply, Finset.sum_apply, Pi.smul_apply]

private lemma shiftDiff_iterate_eq_sum {p k : ℕ} (d r : ℕ) (s : Fin k → ZMod p) :
    ((fun w : Fin k → ZMod p ↦ (shiftE^[d]) w - w)^[r]) s =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ZMod p) ^ (r - j) * ((Nat.choose r j : ℕ) : ZMod p)) • (shiftE^[j * d]) s := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, shiftE_iterate_sum_smul]
    have hshift :
        (∑ j ∈ Finset.range (r + 1),
          ((-1 : ZMod p) ^ (r - j) * ((Nat.choose r j : ℕ) : ZMod p)) •
            (shiftE^[d]) ((shiftE^[j * d]) s)) =
        (∑ j ∈ Finset.range r,
          ((-1 : ZMod p) ^ (r - j) * ((Nat.choose r j : ℕ) : ZMod p)) •
            (shiftE^[(j + 1) * d]) s) +
        (shiftE^[(r + 1) * d]) s := by
      rw [Finset.sum_range_succ]
      have hterm : ∀ j : ℕ, (shiftE^[d]) ((shiftE^[j * d]) s) = (shiftE^[(j + 1) * d]) s := by
        intro j
        rw [← Function.iterate_add_apply, show d + j * d = (j + 1) * d by ring]
      simp only [hterm, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul]
    have hsub :
        (∑ j ∈ Finset.range (r + 1),
          ((-1 : ZMod p) ^ (r - j) * ((Nat.choose r j : ℕ) : ZMod p)) •
            (shiftE^[j * d]) s) =
        (∑ j ∈ Finset.range r,
          ((-1 : ZMod p) ^ (r - (j + 1)) * ((Nat.choose r (j + 1) : ℕ) : ZMod p)) •
            (shiftE^[(j + 1) * d]) s) +
        ((-1 : ZMod p) ^ r) • s := by
      rw [Finset.sum_range_succ']
      simp
    have hrhs :
        (∑ j ∈ Finset.range (r + 2),
          ((-1 : ZMod p) ^ (r + 1 - j) * ((Nat.choose (r + 1) j : ℕ) : ZMod p)) •
            (shiftE^[j * d]) s) =
        (∑ j ∈ Finset.range r,
          ((-1 : ZMod p) ^ (r - j) * ((Nat.choose (r + 1) (j + 1) : ℕ) : ZMod p)) •
            (shiftE^[(j + 1) * d]) s) +
        ((-1 : ZMod p) ^ (r + 1)) • s + (shiftE^[(r + 1) * d]) s := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul,
        Nat.sub_zero, Nat.choose_zero_right, zero_mul, Function.iterate_zero, id_eq,
        Nat.add_sub_add_right]
    rw [hshift, hsub, hrhs]
    have hmid :
        (∑ j ∈ Finset.range r,
          ((-1 : ZMod p) ^ (r - j) * ((Nat.choose r j : ℕ) : ZMod p)) •
            (shiftE^[(j + 1) * d]) s) -
        (∑ j ∈ Finset.range r,
          ((-1 : ZMod p) ^ (r - (j + 1)) * ((Nat.choose r (j + 1) : ℕ) : ZMod p)) •
            (shiftE^[(j + 1) * d]) s) =
        ∑ j ∈ Finset.range r,
          ((-1 : ZMod p) ^ (r - j) * ((Nat.choose (r + 1) (j + 1) : ℕ) : ZMod p)) •
            (shiftE^[(j + 1) * d]) s := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      rw [← sub_smul]
      congr 1
      have hpow : (-1 : ZMod p) ^ (r - j) = (-1 : ZMod p) ^ (r - (j + 1)) * (-1) := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow, Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hneg : -(((-1 : ZMod p) ^ r) • s) = ((-1 : ZMod p) ^ (r + 1)) • s := by
      rw [← neg_smul, pow_succ]
      congr 1
      ring
    ext i
    have hmidi := congrFun hmid i
    have hnegi := congrFun hneg i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hmidi hnegi ⊢
    rw [← hmidi, ← hnegi]
    ring

private lemma neg_one_pow_prime_eq_neg_one {p : ℕ} (hp : Nat.Prime p) :
    (-1 : ZMod p) ^ p = -1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · decide
  · exact (Nat.odd_iff.mpr hodd).neg_one_pow

/-- Standard prime binomial congruence $\binom{p-1}{k} \equiv (-1)^k \pmod p$ for `0 ≤ k < p`. -/
private lemma choose_pred_prime_cast {p : ℕ} (hp : Nat.Prime p) {k : ℕ} (hk : k < p) :
    ((Nat.choose (p - 1) k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hrec := Nat.choose_succ_right_eq (p - 1) k
    have hsub : p - 1 - k = p - (k + 1) := by omega
    rw [hsub] at hrec
    have hcast := congrArg (Nat.cast (R := ZMod p)) hrec
    push_cast at hcast
    have hp_sub : ((p - (k + 1) : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have hsum : (p - (k + 1)) + (k + 1) = p := by omega
      have hs := congrArg (Nat.cast (R := ZMod p)) hsum
      rw [Nat.cast_add, ZMod.natCast_self] at hs
      exact eq_neg_of_add_eq_zero_left hs
    rw [hp_sub, hprev] at hcast
    have hcop : Nat.Coprime (k + 1) p :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        Nat.not_le_of_lt hk (Nat.le_of_dvd (Nat.succ_pos k) hdvd)).symm
    have hinv : ((k + 1 : ℕ) : ZMod p)⁻¹ * ((k + 1 : ℕ) : ZMod p) = 1 := by
      rw [mul_comm, ZMod.mul_inv_eq_gcd, ZMod.val_natCast_of_lt hk, hcop.gcd_eq_one, Nat.cast_one]
    calc
      ((Nat.choose (p - 1) (k + 1) : ℕ) : ZMod p)
          = 1 * ((Nat.choose (p - 1) (k + 1) : ℕ) : ZMod p) := (one_mul _).symm
      _ = ((k + 1 : ℕ) : ZMod p)⁻¹ *
            (((Nat.choose (p - 1) (k + 1) : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p)) := by
          rw [← hinv]; ring
      _ = ((k + 1 : ℕ) : ZMod p)⁻¹ * ((-1 : ZMod p) ^ k * -((k + 1 : ℕ) : ZMod p)) := by
          congr 1
          conv_lhs => rw [Nat.cast_add, Nat.cast_one]
          exact hcast
      _ = (-1 : ZMod p) ^ (k + 1) := by
          have h1 : ((k + 1 : ℕ) : ZMod p)⁻¹ *
              ((-1 : ZMod p) ^ k * -((k + 1 : ℕ) : ZMod p)) =
              -((-1 : ZMod p) ^ k *
                (((k + 1 : ℕ) : ZMod p)⁻¹ * ((k + 1 : ℕ) : ZMod p))) := by ring
          rw [h1, hinv, mul_one, pow_succ]
          ring

private lemma shiftDiff_iterate_prime {p k : ℕ} (hp : Nat.Prime p) (d : ℕ) (s : Fin k → ZMod p) :
    ((fun w : Fin k → ZMod p ↦ (shiftE^[d]) w - w)^[p]) s = (shiftE^[p * d]) s - s := by
  rw [shiftDiff_iterate_eq_sum, Finset.sum_range_succ]
  have hp1 : p = (p - 1) + 1 := by have := hp.pos; omega
  rw [show Finset.range p = Finset.range ((p - 1) + 1) by rw [← hp1], Finset.sum_range_succ']
  have hmid :
      (∑ j ∈ Finset.range (p - 1),
        ((-1 : ZMod p) ^ (p - (j + 1)) * ((Nat.choose p (j + 1) : ℕ) : ZMod p)) •
          (shiftE^[(j + 1) * d]) s) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < p - 1 := Finset.mem_range.mp hj
    have hcast : ((Nat.choose p (j + 1) : ℕ) : ZMod p) = 0 := by
      have hch : Nat.choose p (j + 1) = Nat.choose (p - 1) j + Nat.choose (p - 1) (j + 1) := by
        conv_lhs => rw [hp1]
        exact Nat.choose_succ_succ (p - 1) j
      rw [hch, Nat.cast_add, choose_pred_prime_cast hp (k := j) (by omega),
        choose_pred_prime_cast hp (k := j + 1) (by omega), pow_succ]
      ring
    simp [hcast]
  rw [hmid, zero_add]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_mul,
    Function.iterate_zero, id_eq, Nat.sub_self, pow_zero, Nat.choose_self, one_smul,
    neg_one_pow_prime_eq_neg_one hp, neg_one_smul]
  abel

/-- General prime-$p$ Freshman's dream for $\mathbf{D} = \mathbf{E} - \mathbf{1}$ over
$\mathbb{Z}_p$: for every prime `p`, exponent `m : ℕ`, and word `s : Fin k → ZMod p`,
$\mathbf{D}^{p^m} S = (\mathbf{E}^{p^m} - \mathbf{1}) S$. -/
theorem diffD_iterate_pow_prime {p : ℕ} (hp : Nat.Prime p) (m : ℕ) {k : ℕ} (s : Fin k → ZMod p) :
    (diffD^[p ^ m]) s = (shiftE^[p ^ m]) s - s := by
  induction m generalizing s with
  | zero =>
    rw [pow_zero, Function.iterate_one, Function.iterate_one, diffD_def]
  | succ m ih =>
    have hfun : (diffD (R := ZMod p) (k := k))^[p ^ m] = fun w ↦ (shiftE^[p ^ m]) w - w :=
      funext ih
    rw [pow_succ, Function.iterate_mul, hfun, shiftDiff_iterate_prime hp (p ^ m) s,
      Nat.mul_comm p (p ^ m)]

end PrimeFreshmanDream

/-! ### 2. General prime-$p$ Pascal's triangle construction and difference inversion -/

section PrimePascalRecurrence

/-- The middle-level length-`p * L` block $V$ over $\mathbb{Z}_p$ formed from `p` length-`L` words
`W : Fin p → (Fin L → ZMod p)` using the top `p` rows of Pascal's triangle modulo `p`:
$V_r = \sum_{k=0}^{p-1} \binom{r}{k} W_k$. -/
def pascalSdsV {p L : ℕ} (W : Fin p → (Fin L → ZMod p)) : Fin (p * L) → ZMod p :=
  fun i ↦
    ∑ k : Fin p,
      ((Nat.choose
          (i.1 / (if hL : 0 < L then L else 1))
          k.1 : ℕ) : ZMod p) *
        W k ⟨i.1 % (if hL : 0 < L then L else 1), by
          split_ifs with hL
          · exact Nat.mod_lt _ hL
          · exfalso
            have h0 : L = 0 := Nat.eq_zero_of_not_pos hL
            subst h0
            simp only [mul_zero] at i
            exact Fin.elim0 i⟩

/-- Block-coordinate evaluation of `pascalSdsV W` at block `r : Fin p` and offset `u : Fin L`. -/
@[simp, grind =]
theorem pascalSdsV_apply {p L : ℕ} (W : Fin p → (Fin L → ZMod p)) (r : Fin p) (u : Fin L) :
    pascalSdsV W ⟨r.1 * L + u.1, by
      calc
        r.1 * L + u.1 < r.1 * L + L := Nat.add_lt_add_left u.2 _
        _ = (r.1 + 1) * L := by ring
        _ ≤ p * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt r.2)⟩ =
      ∑ k : Fin p, ((Nat.choose r.1 k.1 : ℕ) : ZMod p) * W k u := by
  have hL : 0 < L := Nat.zero_lt_of_lt u.2
  simp only [pascalSdsV, hL, ↓reduceDIte]
  have hdiv : (r.1 * L + u.1) / L = r.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt u.2, zero_add]
  have hmod : (r.1 * L + u.1) % L = u.1 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
  simp only [hdiv, hmod]

/-- The lifted self-dual sequence $[V, V + \mathbf{1}, \ldots, V + \mathbf{p-1}]$ of length
`p * (p * L)` over $\mathbb{Z}_p$ constructed from `W : Fin p → (Fin L → ZMod p)`. -/
def pascalSdsLift {p L : ℕ} (W : Fin p → (Fin L → ZMod p)) : Fin (p * (p * L)) → ZMod p :=
  mCcrExtend (pascalSdsV W)

/-- Defining equation for `pascalSdsLift`. -/
theorem pascalSdsLift_def {p L : ℕ} (W : Fin p → (Fin L → ZMod p)) :
    pascalSdsLift W = mCcrExtend (pascalSdsV W) := by
  rfl

/-- `pascalSdsLift W` satisfies `IsMCcrWord p` for every `[NeZero p]`. -/
theorem isMCcrWord_pascalSdsLift {p L : ℕ} [NeZero p] (W : Fin p → (Fin L → ZMod p)) :
    IsMCcrWord p (pascalSdsLift W) :=
  isMCcrWord_mCcrExtend (pascalSdsV W)

/-- For prime `p` and $L = p^{n-1}$, `pascalSdsLift W` is a canonical primitive self-dual sequence
of full minimal period $p \cdot p^n = p^{n+1}$. -/
theorem isPrimitiveCanonicalSds_pascalSdsLift_pow_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ)
    (W : Fin p → (Fin (p ^ (n - 1)) → ZMod p)) :
    IsPrimitiveCanonicalSds p (pascalSdsLift W) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpow : p * p ^ (n - 1) = p ^ ((n - 1) + 1) := by ring
  rw [isPrimitiveCanonicalSds_iff, Nat.mul_div_right _ hp.pos, ← isMCcrWord_iff]
  refine ⟨dvd_mul_right p _, ?_, isMCcrWord_pascalSdsLift W⟩
  have haux : ∀ (L' : ℕ), L' = p ^ ((n - 1) + 1) →
      ∀ w : Fin (p * L') → ZMod p, IsMCcrWord p w → HasFullPeriod w := by
    rintro L' rfl w hw
    exact hasFullPeriod_of_isMCcrWord_pow_prime hp ((n - 1) + 1) hw
  exact haux (p * p ^ (n - 1)) hpow (pascalSdsLift W) (isMCcrWord_pascalSdsLift W)

/-- One-step shift on the `p`-tuple of seed words `W : Fin p → (Fin L → ZMod p)`:
`W 0` is dropped, `W 1, ..., W (p - 1)` shift down by one index, and `constWord L 1` enters at
the top. -/
def pascalStep {p L : ℕ} (W : Fin p → (Fin L → ZMod p)) : Fin p → (Fin L → ZMod p) :=
  fun k ↦
    if hk : k.1 + 1 < p then W ⟨k.1 + 1, hk⟩
    else constWord L 1

/-- Coordinate evaluation of `pascalStep`. -/
@[simp, grind =]
theorem pascalStep_apply {p L : ℕ} (W : Fin p → (Fin L → ZMod p)) (k : Fin p) :
    pascalStep W k = if hk : k.1 + 1 < p then W ⟨k.1 + 1, hk⟩ else constWord L 1 := by
  rfl

private lemma pascalSdsV_apply_mod_div {p L : ℕ} [NeZero (p * L)] (hL : 0 < L)
    (W : Fin p → (Fin L → ZMod p)) (j : Fin (p * (p * L))) :
    pascalSdsV W ⟨j.1 % (p * L), Nat.mod_lt _ (NeZero.pos (p * L))⟩ =
      ∑ k : Fin p,
        ((Nat.choose ((j.1 % (p * L)) / L) k.1 : ℕ) : ZMod p) *
          W k ⟨j.1 % L, Nat.mod_lt _ hL⟩ := by
  have hdiv_lt : (j.1 % (p * L)) / L < p :=
    (Nat.div_lt_iff_lt_mul hL).mpr (Nat.mod_lt _ (NeZero.pos (p * L)))
  have hfin : (⟨j.1 % (p * L), Nat.mod_lt _ (NeZero.pos (p * L))⟩ : Fin (p * L)) =
      ⟨((j.1 % (p * L)) / L) * L + j.1 % L, by
        have := Nat.div_add_mod (j.1 % (p * L)) L
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left L p)] at this
        linarith [Nat.mod_lt j.1 (NeZero.pos (p * L))]⟩ := by
    ext; dsimp
    have := Nat.div_add_mod (j.1 % (p * L)) L
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left L p)] at this
    linarith
  rw [hfin, pascalSdsV_apply W ⟨(j.1 % (p * L)) / L, hdiv_lt⟩ ⟨j.1 % L, Nat.mod_lt _ hL⟩]

private lemma pascal_wrap_row_diff {p L : ℕ} (hp : Nat.Prime p)
    (W : Fin p → (Fin L → ZMod p)) (u : Fin L) :
    (∑ k : Fin p, ((Nat.choose 0 k.1 : ℕ) : ZMod p) * W k u) + 1 -
      (∑ k : Fin p, ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * W k u) =
    ∑ k : Fin p, ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * pascalStep W k u := by
  have hsum0 : (∑ k : Fin p, ((Nat.choose 0 k.1 : ℕ) : ZMod p) * W k u) =
      W ⟨0, hp.pos⟩ u := by
    rw [Finset.sum_eq_single ⟨0, hp.pos⟩]
    · simp
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hrhs_split :
      (∑ k : Fin p, ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * pascalStep W k u) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ 0 < j.1),
          ((Nat.choose (p - 1) (j.1 - 1) : ℕ) : ZMod p) * W j u) +
        ((Nat.choose (p - 1) (p - 1) : ℕ) : ZMod p) * 1 := by
    have hp_mem : (⟨p - 1, by have := hp.pos; omega⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ hp_mem, add_comm]
    congr 1
    · refine Finset.sum_bij (fun (k : Fin p) hk_mem ↦ (⟨k.1 + 1, by
          have hk_ne : k ≠ ⟨p - 1, by have := hp.pos; omega⟩ := (Finset.mem_erase.mp hk_mem).1
          have : k.1 ≠ p - 1 := fun h ↦ hk_ne (Fin.ext h)
          omega⟩ : Fin p)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro k₁ _ k₂ _ heq
        have hval := congrArg Fin.val heq
        dsimp at hval; ext; omega
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · ext; dsimp; omega
      · intro k hk
        have hk_ne : k ≠ ⟨p - 1, by have := hp.pos; omega⟩ := (Finset.mem_erase.mp hk).1
        have : k.1 ≠ p - 1 := fun h ↦ hk_ne (Fin.ext h)
        have hklt : k.1 + 1 < p := by omega
        simp only [pascalStep_apply, hklt, ↓reduceDIte, Nat.add_sub_cancel]
    · have hnot : ¬ (p - 1 + 1 < p) := by have := hp.pos; omega
      simp only [pascalStep_apply, hnot, ↓reduceDIte, constWord_apply]
  have hlhs_split :
      (∑ k : Fin p, ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * W k u) =
        W ⟨0, hp.pos⟩ u +
        ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ 0 < j.1),
          ((Nat.choose (p - 1) j.1 : ℕ) : ZMod p) * W j u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hp.pos⟩)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
      true_and, ne_eq, Fin.ext_iff]
    omega
  rw [hsum0, hrhs_split, hlhs_split, Nat.choose_self, Nat.cast_one, one_mul]
  have hsum_alt :
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ 0 < j.1),
        (((Nat.choose (p - 1) (j.1 - 1) : ℕ) : ZMod p) * W j u +
          ((Nat.choose (p - 1) j.1 : ℕ) : ZMod p) * W j u)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [choose_pred_prime_cast hp (by omega), choose_pred_prime_cast hp j.2,
      show (-1 : ZMod p) ^ j.1 = (-1 : ZMod p) ^ (j.1 - 1) * (-1) by
        rw [← pow_succ]; congr 1; omega]
    ring
  have hcombine :
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ 0 < j.1),
        ((Nat.choose (p - 1) (j.1 - 1) : ℕ) : ZMod p) * W j u) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ 0 < j.1),
        ((Nat.choose (p - 1) j.1 : ℕ) : ZMod p) * W j u) = 0 := by
    rw [← Finset.sum_add_distrib, hsum_alt]
  have hneg := eq_neg_of_add_eq_zero_left hcombine
  rw [hneg]; ring

private lemma pascal_inner_row_diff {p L : ℕ} {r : ℕ} (hr1 : r + 1 < p)
    (W W' : Fin p → (Fin L → ZMod p))
    (hstep : ∀ (k : Fin p) (hk : k.1 + 1 < p), W' k = W ⟨k.1 + 1, hk⟩) (u : Fin L) :
    (∑ k : Fin p, ((Nat.choose (r + 1) k.1 : ℕ) : ZMod p) * W k u) -
      (∑ k : Fin p, ((Nat.choose r k.1 : ℕ) : ZMod p) * W k u) =
    ∑ k : Fin p, ((Nat.choose r k.1 : ℕ) : ZMod p) * W' k u := by
  rw [← Finset.sum_sub_distrib]
  have hsplit_lhs :
      (∑ k : Fin p,
        (((Nat.choose (r + 1) k.1 : ℕ) : ZMod p) * W k u -
          ((Nat.choose r k.1 : ℕ) : ZMod p) * W k u)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ 0 < k.1),
        ((Nat.choose r (k.1 - 1) : ℕ) : ZMod p) * W k u := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin p ↦ 0 < k.1)]
    have hzero :
        (∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ ¬ 0 < k.1),
          (((Nat.choose (r + 1) k.1 : ℕ) : ZMod p) * W k u -
            ((Nat.choose r k.1 : ℕ) : ZMod p) * W k u)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      have hk0 : k.1 = 0 := by omega
      simp [hk0, sub_self]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
    rw [hm, Nat.choose_succ_succ, Nat.cast_add, add_mul, add_sub_cancel_right,
      Nat.succ_sub_one]
  rw [hsplit_lhs, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨p - 1, by omega⟩)]
  have hlast0 : ((Nat.choose r (p - 1) : ℕ) : ZMod p) * W' ⟨p - 1, by omega⟩ u = 0 := by
    simp [Nat.choose_eq_zero_of_lt (by omega : r < p - 1)]
  rw [hlast0, zero_add]
  refine Finset.sum_bij (fun (k : Fin p) _ ↦ (⟨k.1 - 1, by omega⟩ : Fin p)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter] at hk₁ hk₂
    have hval := congrArg Fin.val heq
    dsimp only at hval
    ext; omega
  · intro j hj
    have hj_ne : j ≠ ⟨p - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
    have : j.1 ≠ p - 1 := fun h ↦ hj_ne (Fin.ext h)
    refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    ext; dsimp
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hklt : k.1 - 1 + 1 < p := by omega
    rw [hstep ⟨k.1 - 1, by omega⟩ hklt]
    congr 2; ext; dsimp; omega

/-- For prime `p` and `0 < L`, applying $\mathbf{E}^L - \mathbf{1}$ to `pascalSdsLift W` yields
the $p$-fold periodic repetition of `pascalSdsV (pascalStep W)`. -/
theorem blockDiff_pascalSdsLift {p L : ℕ} (hp : Nat.Prime p) (hL : 0 < L)
    (W : Fin p → (Fin L → ZMod p)) :
    have : NeZero (p * L) := ⟨(Nat.mul_pos hp.pos hL).ne'⟩
    (shiftE^[L]) (pascalSdsLift W) - pascalSdsLift W =
      periodicRepeat (p * (p * L)) (pascalSdsV (pascalStep W)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p * L) := ⟨(Nat.mul_pos hp.pos hL).ne'⟩
  have : NeZero (p * (p * L)) := ⟨(Nat.mul_pos hp.pos (NeZero.pos (p * L))).ne'⟩
  have hL_dvd_ppL : L ∣ p * (p * L) := ⟨p * p, by ring⟩
  ext i
  rw [Pi.sub_apply, shiftE_iterate_apply_val]
  have hcoord : ∀ (W' : Fin p → (Fin L → ZMod p)) (j : Fin (p * (p * L))),
      pascalSdsLift W' j =
        (∑ k : Fin p,
          ((Nat.choose ((j.1 % (p * L)) / L) k.1 : ℕ) : ZMod p) *
            W' k ⟨j.1 % L, Nat.mod_lt _ hL⟩) +
        ((j.1 / (p * L) : ℕ) : ZMod p) := fun W' j ↦ by
    rw [pascalSdsLift_def, mCcrExtend_apply, pascalSdsV_apply_mod_div hL W' j]
  have hcoord_rep : ∀ (W' : Fin p → (Fin L → ZMod p)) (j : Fin (p * (p * L))),
      periodicRepeat (p * (p * L)) (pascalSdsV W') j =
        ∑ k : Fin p,
          ((Nat.choose ((j.1 % (p * L)) / L) k.1 : ℕ) : ZMod p) *
            W' k ⟨j.1 % L, Nat.mod_lt _ hL⟩ := fun W' j ↦ by
    rw [periodicRepeat_apply, pascalSdsV_apply_mod_div hL W' j]
  rw [hcoord W _, hcoord W i, hcoord_rep (pascalStep W) i]
  set q := i.1 / (p * L)
  set rem := i.1 % (p * L)
  set r := rem / L
  set u : Fin L := ⟨i.1 % L, Nat.mod_lt _ hL⟩
  have hr_lt : r < p := (Nat.div_lt_iff_lt_mul hL).mpr (Nat.mod_lt _ (NeZero.pos (p * L)))
  have hq_lt : q < p := (Nat.div_lt_iff_lt_mul (NeZero.pos (p * L))).mpr i.2
  have hrem_eq : rem = r * L + u.1 := by
    have := Nat.div_add_mod rem L
    dsimp only [r, u]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left L p)] at this
    nlinarith
  have hi_eq : i.1 = q * (p * L) + (r * L + u.1) := by
    have h1 := Nat.div_add_mod i.1 (p * L)
    have hq_eq : p * L * q = q * (p * L) := Nat.mul_comm _ _
    change p * L * q + rem = i.1 at h1
    linarith
  have hu_shift : ((i.1 + L) % (p * (p * L))) % L = u.1 := by
    rw [Nat.mod_mod_of_dvd _ hL_dvd_ppL, Nat.add_mod_right]
  have hfin_u :
      (⟨((i.1 + L) % (p * (p * L))) % L, Nat.mod_lt _ hL⟩ : Fin L) = u :=
    Fin.ext hu_shift
  rw [hfin_u]
  clear_value q rem r u
  by_cases hr1 : r + 1 < p
  · have hlt_rem : (r + 1) * L + u.1 < p * L := by
      calc
        (r + 1) * L + u.1 < (r + 1) * L + L := Nat.add_lt_add_left u.2 _
        _ = (r + 2) * L := by ring
        _ ≤ p * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hr1)
    have hlt_all : i.1 + L < p * (p * L) := by
      have h1 : q + 1 ≤ p := Nat.succ_le_of_lt hq_lt
      rw [hi_eq]
      calc
        q * (p * L) + (r * L + u.1) + L
            = q * (p * L) + ((r + 1) * L + u.1) := by ring
        _ < q * (p * L) + p * L := Nat.add_lt_add_left hlt_rem _
        _ = (q + 1) * (p * L) := by ring
        _ ≤ p * (p * L) := Nat.mul_le_mul_right (p * L) h1
    have hmod_all : (i.1 + L) % (p * (p * L)) = q * (p * L) + ((r + 1) * L + u.1) := by
      rw [Nat.mod_eq_of_lt hlt_all, hi_eq]; ring
    have hq' : ((i.1 + L) % (p * (p * L))) / (p * L) = q := by
      rw [hmod_all, add_comm, Nat.add_mul_div_right _ _ (NeZero.pos (p * L)),
        Nat.div_eq_of_lt hlt_rem, zero_add]
    have hr' : (((i.1 + L) % (p * (p * L))) % (p * L)) / L = r + 1 := by
      rw [hmod_all, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_rem,
        add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt u.2, zero_add]
    rw [hq', hr', add_sub_add_right_eq_sub]
    exact pascal_inner_row_diff hr1 W (pascalStep W)
      (fun k hk ↦ by simp [pascalStep_apply, hk]) u
  · have hr_eq : r = p - 1 := by omega
    have hi_add : i.1 + L = (q + 1) * (p * L) + u.1 := by
      rw [hi_eq, hr_eq]
      have hp1 : p - 1 + 1 = p := by omega
      calc
        q * (p * L) + ((p - 1) * L + u.1) + L
            = q * (p * L) + ((p - 1 + 1) * L) + u.1 := by ring
        _ = (q + 1) * (p * L) + u.1 := by rw [hp1]; ring
    have hu_lt_pL : u.1 < p * L := Nat.lt_of_lt_of_le u.2 (Nat.le_mul_of_pos_left L hp.pos)
    by_cases hq1 : q + 1 < p
    · have hlt_all : (q + 1) * (p * L) + u.1 < p * (p * L) := by
        calc
          (q + 1) * (p * L) + u.1 < (q + 1) * (p * L) + p * L := Nat.add_lt_add_left hu_lt_pL _
          _ = (q + 2) * (p * L) := by ring
          _ ≤ p * (p * L) := Nat.mul_le_mul_right (p * L) (Nat.succ_le_of_lt hq1)
      have hmod_all : (i.1 + L) % (p * (p * L)) = (q + 1) * (p * L) + u.1 := by
        rw [hi_add, Nat.mod_eq_of_lt hlt_all]
      have hq' : ((i.1 + L) % (p * (p * L))) / (p * L) = q + 1 := by
        rw [hmod_all, add_comm, Nat.add_mul_div_right _ _ (NeZero.pos (p * L)),
          Nat.div_eq_of_lt hu_lt_pL, zero_add]
      have hr' : (((i.1 + L) % (p * (p * L))) % (p * L)) / L = 0 := by
        rw [hmod_all, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt_pL,
          Nat.div_eq_of_lt u.2]
      rw [hq', hr', hr_eq, Nat.cast_succ]
      rw [← pascal_wrap_row_diff hp W u]
      ring
    · have hq_eq : q = p - 1 := by omega
      have hi_wrap : i.1 + L = u.1 + p * (p * L) := by
        rw [hi_add, hq_eq]
        have hp1 : p - 1 + 1 = p := by omega
        calc
          (p - 1 + 1) * (p * L) + u.1 = p * (p * L) + u.1 := by rw [hp1]
          _ = u.1 + p * (p * L) := by ring
      have hu_lt_all : u.1 < p * (p * L) :=
        Nat.lt_of_lt_of_le hu_lt_pL (Nat.le_mul_of_pos_left (p * L) hp.pos)
      have hmod_all : (i.1 + L) % (p * (p * L)) = u.1 := by
        rw [hi_wrap, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt_all]
      have hq' : ((i.1 + L) % (p * (p * L))) / (p * L) = 0 := by
        rw [hmod_all, Nat.div_eq_of_lt hu_lt_pL]
      have hr' : (((i.1 + L) % (p * (p * L))) % (p * L)) / L = 0 := by
        rw [hmod_all, Nat.mod_eq_of_lt hu_lt_pL, Nat.div_eq_of_lt u.2]
      have hp_cast : ((p - 1 : ℕ) : ZMod p) = -1 := by
        have hsum : (p - 1) + 1 = p := by omega
        have hs := congrArg (Nat.cast (R := ZMod p)) hsum
        push_cast at hs
        rw [ZMod.natCast_self] at hs
        exact eq_neg_of_add_eq_zero_left hs
      rw [hq', hr', hr_eq, hq_eq, Nat.cast_zero, hp_cast, ← pascal_wrap_row_diff hp W u]
      ring

/-- Iterating `pascalStep` `p - 1` times shifts `W (p - 1)` to index `0` and fills the remaining
entries with `constWord L 1`. -/
theorem pascalStep_iterate_pred {p L : ℕ} (hp : 0 < p) (W : Fin p → (Fin L → ZMod p)) :
    (pascalStep^[p - 1]) W = fun k ↦ if k.1 = 0 then W ⟨p - 1, by omega⟩ else constWord L 1 := by
  have hgen : ∀ r : ℕ, r ≤ p - 1 → ∀ k : Fin p,
      ((pascalStep^[r]) W) k =
        if hk : k.1 + r < p then W ⟨k.1 + r, hk⟩ else constWord L 1 := by
    intro r
    induction r with
    | zero =>
      intro _ k
      simp [k.2]
    | succ r ih =>
      intro hr k
      rw [Function.iterate_succ_apply', pascalStep_apply]
      by_cases hk1 : k.1 + 1 < p
      · simp only [hk1, ↓reduceDIte, ih (by omega)]
        by_cases hkr : k.1 + (r + 1) < p
        · have hkr' : k.1 + 1 + r < p := by omega
          simp only [hkr', hkr, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        · have hkr' : ¬ (k.1 + 1 + r < p) := by omega
          simp only [hkr', hkr, ↓reduceDIte]
      · simp only [hk1, ↓reduceDIte]
        have hnot2 : ¬ (k.1 + (r + 1) < p) := by omega
        simp only [hnot2, ↓reduceDIte]
  ext k
  rw [hgen (p - 1) le_rfl k]
  by_cases hkp : k.1 + (p - 1) < p
  · have hk0 : k.1 = 0 := by omega
    simp only [hkp, ↓reduceDIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk0)]
    congr 1; ext; dsimp; omega
  · have hk0 : k.1 ≠ 0 := by omega
    simp only [hkp, ↓reduceDIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk0)]

/-- Zero-padded step on the `p`-tuple `W : Fin p → (Fin L → ZMod p)`:
`W 0` is dropped, `W 1, ..., W (p - 1)` shift down by one index, and `0` enters at the top. -/
def pascalStepZero {p L : ℕ} (W : Fin p → (Fin L → ZMod p)) : Fin p → (Fin L → ZMod p) :=
  fun k ↦
    if hk : k.1 + 1 < p then W ⟨k.1 + 1, hk⟩
    else 0

/-- Coordinate evaluation of `pascalStepZero`. -/
@[simp, grind =]
theorem pascalStepZero_apply {p L : ℕ} (W : Fin p → (Fin L → ZMod p)) (k : Fin p) :
    pascalStepZero W k = if hk : k.1 + 1 < p then W ⟨k.1 + 1, hk⟩ else 0 := by
  rfl

/-- Iterating `pascalStepZero` `r` times (`r ≤ p - 1`) shifts `W` left by `r` and zero-pads. -/
theorem pascalStepZero_iterate {p L : ℕ} (W : Fin p → (Fin L → ZMod p)) {r : ℕ}
    (hr : r ≤ p - 1) (k : Fin p) :
    ((pascalStepZero^[r]) W) k =
      if hk : k.1 + r < p then W ⟨k.1 + r, hk⟩ else 0 := by
  induction r generalizing k with
  | zero => simp [k.2]
  | succ r ih =>
    rw [Function.iterate_succ_apply', pascalStepZero_apply]
    by_cases hk1 : k.1 + 1 < p
    · simp only [hk1, ↓reduceDIte, ih (by omega)]
      by_cases hkr : k.1 + (r + 1) < p
      · have hkr' : k.1 + 1 + r < p := by omega
        simp only [hkr', hkr, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hkr' : ¬ (k.1 + 1 + r < p) := by omega
        simp only [hkr', hkr, ↓reduceDIte]
    · simp only [hk1, ↓reduceDIte]
      have hnot2 : ¬ (k.1 + (r + 1) < p) := by omega
      simp only [hnot2, ↓reduceDIte]

/-- For prime `p` and `0 < L`, applying $\mathbf{E}^L - \mathbf{1}$ to `pascalSdsV W` gives
`pascalSdsV (pascalStepZero W)`. -/
theorem blockDiff_pascalSdsV {p L : ℕ} (hp : Nat.Prime p) (hL : 0 < L)
    (W : Fin p → (Fin L → ZMod p)) :
    (shiftE^[L]) (pascalSdsV W) - pascalSdsV W = pascalSdsV (pascalStepZero W) := by
  have : NeZero (p * L) := ⟨(Nat.mul_pos hp.pos hL).ne'⟩
  ext i
  rw [Pi.sub_apply, shiftE_iterate_apply_val]
  set r := i.1 / L
  set u : Fin L := ⟨i.1 % L, Nat.mod_lt _ hL⟩
  have hr : r < p := (Nat.div_lt_iff_lt_mul hL).mpr i.2
  have hi_eq : i.1 = r * L + u.1 := by
    have := Nat.div_add_mod i.1 L; dsimp only [r, u]; nlinarith
  have hi_fin : i = ⟨r * L + u.1, by linarith [i.2]⟩ := Fin.ext hi_eq
  clear_value r u
  by_cases hr1 : r + 1 < p
  · have hlt : (r + 1) * L + u.1 < p * L := by
      calc
        (r + 1) * L + u.1 < (r + 1) * L + L := Nat.add_lt_add_left u.2 _
        _ = (r + 2) * L := by ring
        _ ≤ p * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hr1)
    have hfin : (⟨(i.1 + L) % (p * L), Nat.mod_lt _ (NeZero.pos (p * L))⟩ : Fin (p * L)) =
        ⟨(r + 1) * L + u.1, hlt⟩ := by
      ext; dsimp
      rw [show i.1 + L = (r + 1) * L + u.1 by rw [hi_eq]; ring, Nat.mod_eq_of_lt hlt]
    rw [hfin, hi_fin, pascalSdsV_apply W ⟨r + 1, hr1⟩ u, pascalSdsV_apply W ⟨r, hr⟩ u,
      pascalSdsV_apply (pascalStepZero W) ⟨r, hr⟩ u]
    exact pascal_inner_row_diff hr1 W (pascalStepZero W)
      (fun k hk ↦ by simp [pascalStepZero_apply, hk]) u
  · have hr_eq : r = p - 1 := by omega
    have hu_lt : u.1 < p * L := Nat.lt_of_lt_of_le u.2 (Nat.le_mul_of_pos_left L hp.pos)
    have hwrap : i.1 + L = u.1 + p * L := by
      rw [hi_eq, hr_eq]
      have hp1 : p - 1 + 1 = p := by omega
      calc
        (p - 1) * L + u.1 + L = (p - 1 + 1) * L + u.1 := by ring
        _ = u.1 + p * L := by rw [hp1]; ring
    have hfin0 : (⟨(i.1 + L) % (p * L), Nat.mod_lt _ (NeZero.pos (p * L))⟩ : Fin (p * L)) =
        ⟨0 * L + u.1, by simpa using hu_lt⟩ := by
      ext; dsimp
      rw [hwrap, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt, zero_mul, zero_add]
    rw [hfin0, hi_fin, pascalSdsV_apply W ⟨0, hp.pos⟩ u, pascalSdsV_apply W ⟨r, hr⟩ u,
      pascalSdsV_apply (pascalStepZero W) ⟨r, hr⟩ u]
    dsimp only; rw [hr_eq]
    have hwrap_eq := pascal_wrap_row_diff hp W u
    have hstep_rel :
        (∑ k : Fin p, ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * pascalStep W k u) =
        (∑ k : Fin p, ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * pascalStepZero W k u) + 1 := by
      have hp_mem : (⟨p - 1, by omega⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ _ hp_mem,
        ← Finset.add_sum_erase Finset.univ _ hp_mem]
      have hnot : ¬ (p - 1 + 1 < p) := by omega
      have hrest :
          (∑ k ∈ Finset.univ.erase ⟨p - 1, by omega⟩,
            ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * pascalStep W k u) =
          ∑ k ∈ Finset.univ.erase ⟨p - 1, by omega⟩,
            ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * pascalStepZero W k u := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k.1 ≠ p - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hklt : k.1 + 1 < p := by omega
        simp only [pascalStep_apply, pascalStepZero_apply, hklt, ↓reduceDIte]
      rw [hrest]
      simp only [pascalStep_apply, pascalStepZero_apply, hnot, ↓reduceDIte, constWord_apply,
        Pi.zero_apply, mul_zero, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
      ring
    rw [hstep_rel] at hwrap_eq
    have hsub :
        (∑ k : Fin p, ((Nat.choose 0 k.1 : ℕ) : ZMod p) * W k u) -
          (∑ k : Fin p, ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * W k u) + 1 =
        (∑ k : Fin p, ((Nat.choose (p - 1) k.1 : ℕ) : ZMod p) * pascalStepZero W k u) + 1 := by
      rw [← hwrap_eq]; ring
    exact add_right_cancel hsub

/-- For prime `p` and `0 < L`, applying $(\mathbf{E}^L - \mathbf{1})^{p-1}$ to `pascalSdsLift W`
yields the $p$-fold periodic repetition of the base Pascal block
`pascalSdsV (fun k ↦ if k.1 = 0 then W (p - 1) else if k.1 = 1 then constWord L 1 else 0)`. -/
theorem blockDiff_iterate_pascalSdsLift {p L : ℕ} (hp : Nat.Prime p) (hL : 0 < L)
    (W : Fin p → (Fin L → ZMod p)) :
    have : NeZero (p * L) := ⟨(Nat.mul_pos hp.pos hL).ne'⟩
    ((fun s : Fin (p * (p * L)) → ZMod p ↦ (shiftE^[L]) s - s)^[p - 1]) (pascalSdsLift W) =
      periodicRepeat (p * (p * L)) (pascalSdsV
        (fun k ↦ if k.1 = 0 then W ⟨p - 1, by have := hp.pos; omega⟩
          else if k.1 = 1 then constWord L 1 else 0)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p * L) := ⟨(Nat.mul_pos hp.pos hL).ne'⟩
  have hN : 0 < p * (p * L) := Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hL)
  have hdvd : p * L ∣ p * (p * L) := dvd_mul_left _ _
  have hp2 : 2 ≤ p := hp.two_le
  have hstep_rep : ∀ W' : Fin p → (Fin L → ZMod p),
      (shiftE^[L]) (periodicRepeat (p * (p * L)) (pascalSdsV W')) -
          periodicRepeat (p * (p * L)) (pascalSdsV W') =
        periodicRepeat (p * (p * L)) (pascalSdsV (pascalStepZero W')) := fun W' ↦ by
    rw [shiftE_iterate_periodicRepeat hN hdvd, ← blockDiff_pascalSdsV hp hL]; ext i; rfl
  have hiter : ∀ r : ℕ,
      ((fun s : Fin (p * (p * L)) → ZMod p ↦ (shiftE^[L]) s - s)^[r + 1]) (pascalSdsLift W) =
        periodicRepeat (p * (p * L)) (pascalSdsV ((pascalStepZero^[r]) (pascalStep W))) := by
    intro r; induction r with
    | zero => exact blockDiff_pascalSdsLift hp hL W
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, hstep_rep,
        ← Function.iterate_succ_apply' (f := pascalStepZero)]
  have hp1 : p - 1 = (p - 2) + 1 := by omega
  rw [show ((fun s : Fin (p * (p * L)) → ZMod p ↦ (shiftE^[L]) s - s)^[p - 1]) =
      ((fun s : Fin (p * (p * L)) → ZMod p ↦ (shiftE^[L]) s - s)^[(p - 2) + 1]) by rw [hp1],
    hiter (p - 2)]
  congr 2; ext k
  rw [pascalStepZero_iterate (pascalStep W) (by omega) k]
  by_cases hk0 : k.1 = 0
  · have hk_lt : k.1 + (p - 2) < p := by omega
    have hk1 : (⟨k.1 + (p - 2), hk_lt⟩ : Fin p).1 + 1 < p := by dsimp; omega
    simp only [hk_lt, pascalStep_apply, hk1, ↓reduceDIte]
    simp only [hk0, ↓reduceIte]
    congr 1; ext; dsimp; omega
  · by_cases hk1 : k.1 = 1
    · have hk_lt : k.1 + (p - 2) < p := by omega
      have hnot : ¬ ((⟨k.1 + (p - 2), hk_lt⟩ : Fin p).1 + 1 < p) := by dsimp; omega
      simp only [hk_lt, pascalStep_apply, hnot, ↓reduceDIte]
      simp only [hk1, Nat.one_ne_zero, ↓reduceIte]
    · have hnot : ¬ (k.1 + (p - 2) < p) := by omega
      simp only [hnot, ↓reduceDIte, hk0, hk1, ↓reduceIte]

/-- For prime `p`, the base Pascal seed tuple with `W 0 = x`, `W 1 = constWord L 1`, and `0`
elsewhere evaluates to `mCcrExtend x = [X, X + 1, ..., X + (p - 1)]`. -/
theorem pascalSdsV_base_eq_mCcrExtend {p L : ℕ} (hp : Nat.Prime p) (x : Fin L → ZMod p) :
    pascalSdsV (fun k : Fin p ↦ if k.1 = 0 then x else if k.1 = 1 then constWord L 1 else 0) =
      mCcrExtend x := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · ext i; simp only [mul_zero] at i; exact Fin.elim0 i
  · ext i
    set r := i.1 / L
    set u : Fin L := ⟨i.1 % L, Nat.mod_lt _ hL⟩
    have hr : r < p := (Nat.div_lt_iff_lt_mul hL).mpr i.2
    have hi_eq : i.1 = r * L + u.1 := by
      have := Nat.div_add_mod i.1 L; dsimp only [r, u]; nlinarith
    have hi_fin : i = ⟨r * L + u.1, by linarith [i.2]⟩ := Fin.ext hi_eq
    have hp1 : 1 < p := hp.one_lt
    have h01 : (⟨0, hp.pos⟩ : Fin p) ≠ ⟨1, hp1⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [hi_fin, pascalSdsV_apply _ ⟨r, hr⟩ u, mCcrExtend_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hp.pos⟩)]
    have h1mem : (⟨1, hp1⟩ : Fin p) ∈ Finset.univ.erase ⟨0, hp.pos⟩ :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    have hrest :
        (∑ k ∈ (Finset.univ.erase (⟨0, hp.pos⟩ : Fin p)).erase ⟨1, hp1⟩,
          ((Nat.choose r k.1 : ℕ) : ZMod p) *
            (if k.1 = 0 then x else if k.1 = 1 then constWord L 1 else 0) u) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : k ≠ ⟨1, hp1⟩ := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ ⟨0, hp.pos⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hne0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hne1 : k.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
      simp [hne0, hne1]
    rw [hrest, add_zero]
    have hdiv : (r * L + u.1) / L = r := by
      rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt u.2, zero_add]
    have hmod : (r * L + u.1) % L = u.1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ↓reduceIte, Nat.one_ne_zero,
      Nat.choose_one_right, constWord_apply, mul_one, hdiv]
    congr 2; exact (Fin.ext hmod).symm

/-- For prime `p` and `0 < L`, applying $(\mathbf{E}^L - \mathbf{1})^{p-1}$ to `pascalSdsLift W`
recovers $p$ periodic copies of `mCcrExtend (W (p - 1))`. -/
theorem blockDiff_iterate_pascalSdsLift_eq_mCcrExtend {p L : ℕ} (hp : Nat.Prime p) (hL : 0 < L)
    (W : Fin p → (Fin L → ZMod p)) :
    have : NeZero (p * L) := ⟨(Nat.mul_pos hp.pos hL).ne'⟩
    ((fun s : Fin (p * (p * L)) → ZMod p ↦ (shiftE^[L]) s - s)^[p - 1]) (pascalSdsLift W) =
      periodicRepeat (p * (p * L)) (mCcrExtend (W ⟨p - 1, by have := hp.pos; omega⟩)) := by
  rw [blockDiff_iterate_pascalSdsLift hp hL W, pascalSdsV_base_eq_mCcrExtend hp]

/-- For prime `p` and block length $L = p^{n-1}$, applying $\mathbf{D}^{p^{n-1}}$ exactly
$p - 1$ times to `pascalSdsLift W` recovers $p$ periodic copies of
`mCcrExtend (W (p - 1))`. -/
theorem diffD_iterate_pred_pow_prime_pascalSdsLift {p : ℕ} (hp : Nat.Prime p) (n : ℕ)
    (W : Fin p → (Fin (p ^ (n - 1)) → ZMod p)) :
    have : NeZero (p * p ^ (n - 1)) := ⟨(Nat.mul_pos hp.pos (pow_pos hp.pos _)).ne'⟩
    ((diffD^[p ^ (n - 1)])^[p - 1]) (pascalSdsLift W) =
      periodicRepeat (p * (p * p ^ (n - 1)))
        (mCcrExtend (W ⟨p - 1, by have := hp.pos; omega⟩)) := by
  have hfun : (diffD (R := ZMod p) (k := p * (p * p ^ (n - 1))))^[p ^ (n - 1)] =
      fun s ↦ (shiftE^[p ^ (n - 1)]) s - s :=
    funext (diffD_iterate_pow_prime hp (n - 1))
  rw [hfun]
  exact blockDiff_iterate_pascalSdsLift_eq_mCcrExtend hp (pow_pos hp.pos (n - 1)) W

/-! ### 3. Word-level bijectivity and zero-start necklace uniqueness and surjectivity -/

/-- `pascalSdsV` is injective on `Fin p → (Fin L → ZMod p)` by lower-triangularity of Pascal's
triangle. -/
theorem pascalSdsV_injective {p L : ℕ} :
    Function.Injective (pascalSdsV (p := p) (L := L)) := by
  intro W₁ W₂ hV
  have hrec : ∀ n : ℕ, (hn : n < p) → W₁ ⟨n, hn⟩ = W₂ ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      ext u
      have hu := congrFun hV ⟨n * L + u.1, by
        calc
          n * L + u.1 < n * L + L := Nat.add_lt_add_left u.2 _
          _ = (n + 1) * L := by ring
          _ ≤ p * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hn)⟩
      rw [pascalSdsV_apply W₁ ⟨n, hn⟩ u, pascalSdsV_apply W₂ ⟨n, hn⟩ u] at hu
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨n, hn⟩),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨n, hn⟩)] at hu
      have hrest :
          (∑ k ∈ Finset.univ.erase ⟨n, hn⟩, ((Nat.choose n k.1 : ℕ) : ZMod p) * W₁ k u) =
          ∑ k ∈ Finset.univ.erase ⟨n, hn⟩, ((Nat.choose n k.1 : ℕ) : ZMod p) * W₂ k u := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k.1 ≠ n := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · rw [ih k.1 hlt k.2]
        · simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hrest, Nat.choose_self, Nat.cast_one, one_mul, one_mul] at hu
      exact add_right_cancel hu
  ext r u
  exact congrFun (hrec r.1 r.2) u

/-- Word-level injectivity of `pascalSdsLift` on `Fin p → (Fin L → ZMod p)`. -/
theorem pascalSdsLift_injective {p L : ℕ} [NeZero p] :
    Function.Injective (pascalSdsLift (p := p) (L := L)) := by
  intro W₁ W₂ h
  exact pascalSdsV_injective (mCcrExtend_injective h)

/-- Every `IsMCcrWord p` sequence of length `p * (p * L)` is uniquely of the form
`pascalSdsLift W`. -/
theorem existsUnique_pascalSdsLift_of_isMCcrWord {p L : ℕ} [NeZero p]
    {s : Fin (p * (p * L)) → ZMod p} (hs : IsMCcrWord p s) :
    ∃! W : Fin p → (Fin L → ZMod p), pascalSdsLift W = s := by
  let f : (Fin p → (Fin L → ZMod p)) → {w : Fin (p * (p * L)) → ZMod p // IsMCcrWord p w} :=
    fun W ↦ ⟨pascalSdsLift W, isMCcrWord_pascalSdsLift W⟩
  have hinj : Function.Injective f := fun W₁ W₂ h ↦
    pascalSdsLift_injective (congrArg Subtype.val h)
  have hcard :
      Fintype.card (Fin p → (Fin L → ZMod p)) =
        Fintype.card {w : Fin (p * (p * L)) → ZMod p // IsMCcrWord p w} := by
    rw [Fintype.card_congr (mCcrExtendEquiv p (p * L)).symm]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  obtain ⟨W, hW⟩ := hbij.2 ⟨s, hs⟩
  refine ⟨W, congrArg Subtype.val hW, fun W' hW' ↦ ?_⟩
  exact pascalSdsLift_injective (hW'.trans (congrArg Subtype.val hW).symm)

private lemma pascalSdsLift_zero {p L : ℕ} (hp : 0 < p) (hL : 0 < L)
    (W : Fin p → (Fin L → ZMod p)) :
    pascalSdsLift W ⟨0, Nat.mul_pos hp (Nat.mul_pos hp hL)⟩ = W ⟨0, hp⟩ ⟨0, hL⟩ := by
  rw [pascalSdsLift_def, mCcrExtend_apply]
  have hfin : (⟨0 % (p * L), Nat.mod_lt _ (Nat.mul_pos hp hL)⟩ : Fin (p * L)) =
      ⟨(⟨0, hp⟩ : Fin p).1 * L + (⟨0, hL⟩ : Fin L).1, by
        calc
          (⟨0, hp⟩ : Fin p).1 * L + (⟨0, hL⟩ : Fin L).1
              < (⟨0, hp⟩ : Fin p).1 * L + L := Nat.add_lt_add_left hL _
          _ = ((⟨0, hp⟩ : Fin p).1 + 1) * L := by ring
          _ ≤ p * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hp)⟩ := by
    ext; simp
  rw [hfin, pascalSdsV_apply, Nat.zero_div, Nat.cast_zero, add_zero,
    Finset.sum_eq_single ⟨0, hp⟩]
  · simp
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0)]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Zero-start necklace surjectivity for the prime-$p$ Pascal construction: every `IsMCcrWord p`
word `s` of length `p * (p * L)` (`0 < L`) is cyclically equivalent to `pascalSdsLift W` for some
seed tuple `W` whose initial entry `W 0 0` is `0`. -/
theorem exists_pascalSdsLift_zero_start_necklace_of_isMCcrWord {p L : ℕ} (hp : Nat.Prime p)
    (hL : 0 < L) {s : Fin (p * (p * L)) → ZMod p} (hs : IsMCcrWord p s) :
    ∃ W : Fin p → (Fin L → ZMod p),
      W ⟨0, hp.pos⟩ ⟨0, hL⟩ = 0 ∧ Necklace.mk s = Necklace.mk (pascalSdsLift W) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hN : 0 < p * (p * L) := Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hL)
  let c : ZMod p := s ⟨0, hN⟩
  let q : ℕ := (-c).val
  let s' : Fin (p * (p * L)) → ZMod p := (shiftE^[q * (p * L)]) s
  have hs' : IsMCcrWord p s' := hs.shiftE_iterate (q * (p * L))
  obtain ⟨W, hW, _⟩ := existsUnique_pascalSdsLift_of_isMCcrWord hs'
  refine ⟨W, ?_, ?_⟩
  · have h0 := congrFun hW ⟨0, hN⟩
    rw [pascalSdsLift_zero hp.pos hL W] at h0
    have hs'0 : s' ⟨0, hN⟩ = 0 := by
      dsimp only [s']
      rw [hs.shiftE_iterate_mul q, Pi.add_apply, constWord_apply]
      dsimp only [q, c]
      rw [ZMod.natCast_zmod_val, add_neg_cancel]
    exact h0.trans hs'0
  · rw [hW]
    exact (necklace_mk_shiftE_iterate (q * (p * L)) s).symm

/-- Cyclic-equivalence uniqueness for the prime-$p$ Pascal construction: for fixed top seed
`W₁ (p - 1) = W₂ (p - 1)` whose extension `mCcrExtend (W₁ (p - 1))` has full minimal period
`p * L`, zero-start tuples `W₁`, `W₂` generating the same necklace must be equal. -/
theorem necklace_mk_pascalSdsLift_injective {p L : ℕ} (hp : Nat.Prime p) (hL : 0 < L)
    {W₁ W₂ : Fin p → (Fin L → ZMod p)}
    (htop : W₁ ⟨p - 1, by have := hp.pos; omega⟩ = W₂ ⟨p - 1, by have := hp.pos; omega⟩)
    (hfull : HasFullPeriod (mCcrExtend (W₁ ⟨p - 1, by have := hp.pos; omega⟩)))
    (hz₁ : W₁ ⟨0, hp.pos⟩ ⟨0, hL⟩ = 0) (hz₂ : W₂ ⟨0, hp.pos⟩ ⟨0, hL⟩ = 0)
    (heq : Necklace.mk (pascalSdsLift W₁) = Necklace.mk (pascalSdsLift W₂)) :
    W₁ = W₂ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p * L) := ⟨(Nat.mul_pos hp.pos hL).ne'⟩
  have hN : 0 < p * (p * L) := Nat.mul_pos hp.pos (Nat.mul_pos hp.pos hL)
  have hdvdN : p * L ∣ p * (p * L) := dvd_mul_left (p * L) p
  obtain ⟨k, hk⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp heq
  let T : (Fin (p * (p * L)) → ZMod p) → (Fin (p * (p * L)) → ZMod p) :=
    fun s ↦ (shiftE^[L]) s - s
  have hT_comm : ∀ (r : ℕ) (w : Fin (p * (p * L)) → ZMod p),
      (T^[r]) ((shiftE^[k]) w) = (shiftE^[k]) ((T^[r]) w) := by
    intro r w
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [T]
      ext i
      simp only [Pi.sub_apply, shiftE_iterate_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm]
  have h1 := blockDiff_iterate_pascalSdsLift_eq_mCcrExtend hp hL W₁
  have h2 := blockDiff_iterate_pascalSdsLift_eq_mCcrExtend hp hL W₂
  rw [← htop] at h2
  have hper_rep :
      (shiftE^[k]) (periodicRepeat (p * (p * L))
        (mCcrExtend (W₁ ⟨p - 1, by have := hp.pos; omega⟩))) =
      periodicRepeat (p * (p * L)) (mCcrExtend (W₁ ⟨p - 1, by have := hp.pos; omega⟩)) := by
    calc
      (shiftE^[k]) (periodicRepeat (p * (p * L))
          (mCcrExtend (W₁ ⟨p - 1, by have := hp.pos; omega⟩)))
          = (shiftE^[k]) ((T^[p - 1]) (pascalSdsLift W₁)) := congrArg (shiftE^[k]) h1.symm
      _ = (T^[p - 1]) ((shiftE^[k]) (pascalSdsLift W₁)) := (hT_comm (p - 1) _).symm
      _ = (T^[p - 1]) (pascalSdsLift W₂) := congrArg (T^[p - 1]) hk
      _ = periodicRepeat (p * (p * L))
            (mCcrExtend (W₁ ⟨p - 1, by have := hp.pos; omega⟩)) := h2
  rw [shiftE_iterate_periodicRepeat hN hdvdN] at hper_rep
  have hper := periodicRepeat_injective hN hdvdN hper_rep
  have hkdvd : p * L ∣ k := by
    rw [← hfull]
    exact (seqPeriod_dvd_iff (NeZero.pos (p * L)) _).mpr hper
  obtain ⟨q, hkq⟩ := hkdvd
  rw [hkq, Nat.mul_comm (p * L) q, (isMCcrWord_pascalSdsLift W₁).shiftE_iterate_mul q] at hk
  have h0 := congrFun hk ⟨0, hN⟩
  rw [Pi.add_apply, constWord_apply, pascalSdsLift_zero hp.pos hL W₁,
    pascalSdsLift_zero hp.pos hL W₂, hz₁, hz₂, zero_add] at h0
  have hword : pascalSdsLift W₁ = pascalSdsLift W₂ := by
    ext i
    have hi := congrFun hk i
    rw [Pi.add_apply, constWord_apply, h0, add_zero] at hi
    exact hi
  exact pascalSdsLift_injective hword

/-- Cyclic-equivalence uniqueness in the prime-power case $L = p^{n-1}$: full minimal period of
`mCcrExtend (W₁ (p - 1))` holds automatically, so distinct zero-start seed tuples with the same
top seed produce distinct necklaces. -/
theorem necklace_mk_pascalSdsLift_pow_prime_injective {p : ℕ} (hp : Nat.Prime p) (n : ℕ)
    {W₁ W₂ : Fin p → (Fin (p ^ (n - 1)) → ZMod p)}
    (htop : W₁ ⟨p - 1, by have := hp.pos; omega⟩ = W₂ ⟨p - 1, by have := hp.pos; omega⟩)
    (hz₁ : W₁ ⟨0, hp.pos⟩ ⟨0, pow_pos hp.pos (n - 1)⟩ = 0)
    (hz₂ : W₂ ⟨0, hp.pos⟩ ⟨0, pow_pos hp.pos (n - 1)⟩ = 0)
    (heq : Necklace.mk (pascalSdsLift W₁) = Necklace.mk (pascalSdsLift W₂)) :
    W₁ = W₂ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfull : HasFullPeriod (mCcrExtend (W₁ ⟨p - 1, by have := hp.pos; omega⟩)) :=
    hasFullPeriod_of_isMCcrWord_pow_prime hp (n - 1) (isMCcrWord_mCcrExtend _)
  exact necklace_mk_pascalSdsLift_injective hp (pow_pos hp.pos (n - 1)) htop hfull hz₁ hz₂ heq

/-! ### 4. Explicit quinary ($m = 5$) Pascal construction -/

/-- Concatenation `[w₀, w₁, w₂, w₃, w₄]` of five length-`L` blocks into a word of length `5 * L`. -/
@[expose] def fiveBlockWord {α : Type*} {L : ℕ} (w₀ w₁ w₂ w₃ w₄ : Fin L → α) : Fin (5 * L) → α :=
  fun i ↦
    if h₀ : i.1 < L then w₀ ⟨i.1, h₀⟩
    else if h₁ : i.1 < 2 * L then w₁ ⟨i.1 - L, by omega⟩
    else if h₂ : i.1 < 3 * L then w₂ ⟨i.1 - 2 * L, by omega⟩
    else if h₃ : i.1 < 4 * L then w₃ ⟨i.1 - 3 * L, by omega⟩
    else w₄ ⟨i.1 - 4 * L, by omega⟩

/-- Coordinate evaluation of `fiveBlockWord`. -/
@[simp, grind =]
theorem fiveBlockWord_apply {α : Type*} {L : ℕ} (w₀ w₁ w₂ w₃ w₄ : Fin L → α)
    (i : Fin (5 * L)) :
    fiveBlockWord w₀ w₁ w₂ w₃ w₄ i =
      if h₀ : i.1 < L then w₀ ⟨i.1, h₀⟩
      else if h₁ : i.1 < 2 * L then w₁ ⟨i.1 - L, by omega⟩
      else if h₂ : i.1 < 3 * L then w₂ ⟨i.1 - 2 * L, by omega⟩
      else if h₃ : i.1 < 4 * L then w₃ ⟨i.1 - 3 * L, by omega⟩
      else w₄ ⟨i.1 - 4 * L, by omega⟩ :=
  rfl

/-- Explicit quinary middle-level block
$V = (Z, Z + Y_3, Z + 2Y_3 + Y_2, Z + 3Y_3 + 3Y_2 + Y_1, Z + 4Y_3 + Y_2 + 4Y_1 + X)$
over $\mathbb{Z}_5$. -/
@[expose] def z5SdsV {L : ℕ} (x y₁ y₂ y₃ z : Fin L → ZMod 5) : Fin (5 * L) → ZMod 5 :=
  fiveBlockWord
    z
    (z + y₃)
    (z + 2 • y₃ + y₂)
    (z + 3 • y₃ + 3 • y₂ + y₁)
    (z + 4 • y₃ + y₂ + 4 • y₁ + x)

private lemma z5SdsV_apply_block {L : ℕ} (x y₁ y₂ y₃ z : Fin L → ZMod 5)
    (r : ℕ) (hr : r < 5) (u : Fin L) :
    z5SdsV x y₁ y₂ y₃ z ⟨r * L + u.1, by
      calc
        r * L + u.1 < r * L + L := Nat.add_lt_add_left u.2 _
        _ = (r + 1) * L := by ring
        _ ≤ 5 * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hr)⟩ =
      ((Nat.choose r 0 : ℕ) : ZMod 5) * z u +
      ((Nat.choose r 1 : ℕ) : ZMod 5) * y₃ u +
      ((Nat.choose r 2 : ℕ) : ZMod 5) * y₂ u +
      ((Nat.choose r 3 : ℕ) : ZMod 5) * y₁ u +
      ((Nat.choose r 4 : ℕ) : ZMod 5) * x u := by
  have hr_cases : r ∈ Finset.range 5 := Finset.mem_range.mpr hr
  fin_cases hr_cases <;>
    simp only [z5SdsV, fiveBlockWord_apply, Pi.add_apply, Pi.smul_apply] <;>
    split_ifs <;> try (have := u.2; omega)
  all_goals
    rw [show (⟨_, _⟩ : Fin L) = u by ext; dsimp; omega]
    generalize z u = c; generalize y₃ u = b₃; generalize y₂ u = b₂
    generalize y₁ u = b₁; generalize x u = a
    revert a b₁ b₂ b₃ c; decide

/-- The explicit quinary middle-level block `z5SdsV` coincides with the $p = 5$ Pascal's triangle
formula `pascalSdsV ![z, y₃, y₂, y₁, x]`. -/
theorem z5SdsV_eq_pascalSdsV {L : ℕ} (x y₁ y₂ y₃ z : Fin L → ZMod 5) :
    z5SdsV x y₁ y₂ y₃ z = pascalSdsV ![z, y₃, y₂, y₁, x] := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · ext i; exact Fin.elim0 i
  · ext i
    set r := i.1 / L
    set u : Fin L := ⟨i.1 % L, Nat.mod_lt _ hL⟩
    have hr : r < 5 := (Nat.div_lt_iff_lt_mul hL).mpr i.2
    have hi_eq : i.1 = r * L + u.1 := by
      have := Nat.div_add_mod i.1 L; dsimp only [r, u]; nlinarith
    have hi_fin : i = ⟨r * L + u.1, by linarith [i.2]⟩ := Fin.ext hi_eq
    rw [hi_fin, pascalSdsV_apply _ ⟨r, hr⟩ u, z5SdsV_apply_block x y₁ y₂ y₃ z r hr u]
    clear_value r u
    have hr_cases : r ∈ Finset.range 5 := Finset.mem_range.mpr hr
    fin_cases hr_cases <;> simp [Fin.sum_univ_five]

/-- The lifted quinary self-dual sequence $[V, V + \mathbf{1}, V + \mathbf{2}, V + \mathbf{3},
V + \mathbf{4}]$ of length `5 * (5 * L)` over $\mathbb{Z}_5$. -/
@[expose] def z5SdsLift {L : ℕ} (x y₁ y₂ y₃ z : Fin L → ZMod 5) : Fin (5 * (5 * L)) → ZMod 5 :=
  pascalSdsLift ![z, y₃, y₂, y₁, x]

/-- Applying $(\mathbf{E}^L - \mathbf{1})^4$ to `z5SdsLift x y₁ y₂ y₃ z` yields $5$ periodic
copies of the base quinary Pascal block. -/
theorem blockDiff_four_z5SdsLift {L : ℕ} (hL : 0 < L) (x y₁ y₂ y₃ z : Fin L → ZMod 5) :
    have : NeZero (5 * L) := ⟨by omega⟩
    ((fun s : Fin (5 * (5 * L)) → ZMod 5 ↦ (shiftE^[L]) s - s)^[4]) (z5SdsLift x y₁ y₂ y₃ z) =
      periodicRepeat (5 * (5 * L)) (pascalSdsV
        (fun k : Fin 5 ↦ if k.1 = 0 then x else if k.1 = 1 then constWord L 1 else 0)) := by
  exact blockDiff_iterate_pascalSdsLift (p := 5) Nat.prime_five hL ![z, y₃, y₂, y₁, x]

/-- Applying $(\mathbf{E}^L - \mathbf{1})^4$ to `z5SdsLift x y₁ y₂ y₃ z` recovers $5$ periodic
copies of `mCcrExtend x = [X, X + 1, X + 2, X + 3, X + 4]`. -/
theorem blockDiff_four_z5SdsLift_eq_mCcrExtend {L : ℕ} (hL : 0 < L)
    (x y₁ y₂ y₃ z : Fin L → ZMod 5) :
    have : NeZero (5 * L) := ⟨by omega⟩
    ((fun s : Fin (5 * (5 * L)) → ZMod 5 ↦ (shiftE^[L]) s - s)^[4]) (z5SdsLift x y₁ y₂ y₃ z) =
      periodicRepeat (5 * (5 * L)) (mCcrExtend x) := by
  rw [blockDiff_four_z5SdsLift hL x y₁ y₂ y₃ z, pascalSdsV_base_eq_mCcrExtend Nat.prime_five]

end PrimePascalRecurrence

end Papers.arxiv_2512_09655
