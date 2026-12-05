module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import Papers.arxiv_2503_09983.PseudoPolynomial
public import Papers.arxiv_2503_09983.ScalarMulNP
public import Papers.arxiv_2503_09983.ScalarNPReductions
public import Papers.arxiv_2503_09983.TropicalInNP
public import Papers.arxiv_2503_09983.TropicalNP3

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Mathlib.Data.Nat.Factorization.Basic

/-!
# NP-Hardness, NP-Completeness, and Weak NP-Completeness of Tropical Matrix Problems

This module completes Section 3 (Lemmas 6–8, Lemma 9 slack-prime construction, Lemma 10, and
Theorem 1) and Section 4 (Theorem 2) from Buchinskiy, Kotov, and Treier, *On tropical
knapsack-type problems* (`arXiv:2503.09983`), under standard Lean axioms, together with
non-commuting $2 \times 2$ intended-domain separation witnesses.

## Main declarations

- **$\mathrm{NP}$-hardness (Lemmas 6–8 and 10)**:
  `sspMaxPlus_isNPHard`, `sspMaxTimes_isNPHard`, `kpMaxPlus_isNPHard`, `kpMaxTimes_isNPHard`.
- **$\mathrm{NP}$-completeness (Theorem 1)**:
  `sspMaxPlus_isNPComplete`, `sspMaxTimes_isNPComplete`, `kpMaxPlus_isNPComplete`,
  `kpMaxTimes_isNPComplete`.
- **Weak $\mathrm{NP}$-completeness (Theorem 2)**:
  `sspMaxPlus_isWeaklyNPComplete`, `sspMaxTimes_isWeaklyNPComplete`,
  `kpMaxPlus_isWeaklyNPComplete`, `kpMaxTimes_isWeaklyNPComplete`.
- **Lemma 9 explicit slack-prime instance**:
  `lemma9SlackInst`, `lemma9SlackInst_mem_pnatMulKP_iff`,
  `lemma9SlackInst_mem_pnatMulSemigroupKP_iff`.
- **Non-commuting $2 \times 2$ separation witnesses**:
  `exists_noncomm_maxPlusMat_two`, `exists_noncomm_maxTimesMat_two`,
  `exists_kpMaxPlus_not_sspMaxPlus`, `exists_kpMaxTimes_not_sspMaxTimes`.

## Source correspondence

- Section 3, Lemmas 6–10 (`\label{Lemma21}`–`\label{Lemma24}`,
  lines 425–613) and Theorem 1 (`\label{Th11}`, lines 617–623).
- Section 4, Theorem 2 (`\label{Th2}`, lines 720–727).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability

/-! ### Section 3: $\mathrm{NP}$-Hardness (Lemmas 6–8 & 10) and Theorem 1 -/

/-- $\mathbf{SSP}(\mathcal{M}_{\max,+}^k)$ is unconditionally $\mathrm{NP}$-hard under
`encodeBinMaxPlusInst k` for every $k \ge 1$. -/
theorem sspMaxPlus_isNPHard (k : ℕ) [NeZero k] :
    IsNPHard (encodeBinMaxPlusInst k) (sspMaxPlus k) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_natAddSemigroupSSP).trans
      (polyTimeManyOneReducible_natAddSemigroupSSP_sspMaxPlus k))

/-- $\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$ is unconditionally $\mathrm{NP}$-hard under
`encodeBinMaxTimesInst k` for every $k \ge 1$. -/
theorem sspMaxTimes_isNPHard (k : ℕ) [NeZero k] :
    IsNPHard (encodeBinMaxTimesInst k) (sspMaxTimes k) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSemigroupSSP).trans
      (polyTimeManyOneReducible_pnatMulSemigroupSSP_sspMaxTimes k))

/-- $\mathbf{KP}(\mathcal{M}_{\max,+}^k)$ is unconditionally $\mathrm{NP}$-hard under
`encodeBinMaxPlusInst k` for every $k \ge 1$. -/
theorem kpMaxPlus_isNPHard (k : ℕ) [NeZero k] :
    IsNPHard (encodeBinMaxPlusInst k) (kpMaxPlus k) :=
  IsNPHard.of_threeSAT_reducible
    (((polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_natAddSSP).trans
      polyTimeManyOneReducible_natAddSSP_natAddSemigroupKP).trans
      (polyTimeManyOneReducible_natAddSemigroupKP_kpMaxPlus k))

/-- $\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$ is unconditionally $\mathrm{NP}$-hard under
`encodeBinMaxTimesInst k` for every $k \ge 1$. -/
theorem kpMaxTimes_isNPHard (k : ℕ) [NeZero k] :
    IsNPHard (encodeBinMaxTimesInst k) (kpMaxTimes k) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_pnatMulSemigroupKP).trans
      (polyTimeManyOneReducible_pnatMulSemigroupKP_kpMaxTimes k))

/-- $\mathbf{SSP}(\mathcal{M}_{\max,+}^k)$ is unconditionally $\mathrm{NP}$-complete under
`encodeBinMaxPlusInst k` for every $k \ge 1$. -/
theorem sspMaxPlus_isNPComplete (k : ℕ) [NeZero k] :
    IsNPComplete (encodeBinMaxPlusInst k) (sspMaxPlus k) :=
  isNPComplete_iff.mpr ⟨sspMaxPlus_inNP k, sspMaxPlus_isNPHard k⟩

/-- $\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$ is unconditionally $\mathrm{NP}$-complete under
`encodeBinMaxTimesInst k` for every $k \ge 1$. -/
theorem sspMaxTimes_isNPComplete (k : ℕ) [NeZero k] :
    IsNPComplete (encodeBinMaxTimesInst k) (sspMaxTimes k) :=
  isNPComplete_iff.mpr ⟨sspMaxTimes_inNP k, sspMaxTimes_isNPHard k⟩

/-- $\mathbf{KP}(\mathcal{M}_{\max,+}^k)$ is unconditionally $\mathrm{NP}$-complete under
`encodeBinMaxPlusInst k` for every $k \ge 1$. -/
theorem kpMaxPlus_isNPComplete (k : ℕ) [NeZero k] :
    IsNPComplete (encodeBinMaxPlusInst k) (kpMaxPlus k) :=
  isNPComplete_iff.mpr ⟨kpMaxPlus_inNP k, kpMaxPlus_isNPHard k⟩

/-- $\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$ is unconditionally $\mathrm{NP}$-complete under
`encodeBinMaxTimesInst k` for every $k \ge 1$. -/
theorem kpMaxTimes_isNPComplete (k : ℕ) [NeZero k] :
    IsNPComplete (encodeBinMaxTimesInst k) (kpMaxTimes k) :=
  isNPComplete_iff.mpr ⟨kpMaxTimes_inNP k, kpMaxTimes_isNPHard k⟩

/-! ### Section 4: Weak $\mathrm{NP}$-Completeness — Theorem 2 -/

/-- $\mathbf{SSP}(\mathcal{M}_{\max,+}^k)$ is weakly $\mathrm{NP}$-complete (both
$\mathrm{NP}$-complete under `encodeBinMaxPlusInst k` and solvable in time polynomial in
$\mathrm{size}_1(I)$). -/
theorem sspMaxPlus_isWeaklyNPComplete (k : ℕ) [NeZero k] :
    IsWeaklyNPComplete (encodeBinMaxPlusInst k) size1InstMaxPlus (sspMaxPlus k) :=
  isWeaklyNPComplete_iff.mpr ⟨sspMaxPlus_isNPComplete k, sspMaxPlus_hasPseudoPolyTimeAlg k⟩

/-- $\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$ is weakly $\mathrm{NP}$-complete (both
$\mathrm{NP}$-complete under `encodeBinMaxTimesInst k` and solvable in time polynomial in
$\mathrm{size}_1(I)$). -/
theorem sspMaxTimes_isWeaklyNPComplete (k : ℕ) [NeZero k] :
    IsWeaklyNPComplete (encodeBinMaxTimesInst k) size1InstMaxTimes (sspMaxTimes k) :=
  isWeaklyNPComplete_iff.mpr ⟨sspMaxTimes_isNPComplete k, sspMaxTimes_hasPseudoPolyTimeAlg k⟩

/-- $\mathbf{KP}(\mathcal{M}_{\max,+}^k)$ is weakly $\mathrm{NP}$-complete (both
$\mathrm{NP}$-complete under `encodeBinMaxPlusInst k` and solvable in time polynomial in
$\mathrm{size}_1(I)$). -/
theorem kpMaxPlus_isWeaklyNPComplete (k : ℕ) [NeZero k] :
    IsWeaklyNPComplete (encodeBinMaxPlusInst k) size1InstMaxPlus (kpMaxPlus k) :=
  isWeaklyNPComplete_iff.mpr ⟨kpMaxPlus_isNPComplete k, kpMaxPlus_hasPseudoPolyTimeAlg k⟩

/-- $\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$ is weakly $\mathrm{NP}$-complete (both
$\mathrm{NP}$-complete under `encodeBinMaxTimesInst k` and solvable in time polynomial in
$\mathrm{size}_1(I)$). -/
theorem kpMaxTimes_isWeaklyNPComplete (k : ℕ) [NeZero k] :
    IsWeaklyNPComplete (encodeBinMaxTimesInst k) size1InstMaxTimes (kpMaxTimes k) :=
  isWeaklyNPComplete_iff.mpr ⟨kpMaxTimes_isNPComplete k, kpMaxTimes_hasPseudoPolyTimeAlg k⟩

/-! ### Explicit $2n$-Weight Slack-Prime Instance -/

/-- The `i`-th slack prime $q_{i+1} = p_{m+i+1}$ above the `m` element primes. -/
noncomputable def slackPrimePNat (m i : ℕ) : ℕ+ :=
  ⟨Nat.nth Nat.Prime (m + i), (Nat.prime_nth_prime (m + i)).pos⟩

/-- Explicit $2n$-weight prime-encoded instance
$(p_{11}p_{12}p_{13}q_1, q_1, \dots, p_{n1}p_{n2}p_{n3}q_n, q_n,
p_1 \cdots p_{3m} q_1 \cdots q_n)$ from Equation (7) in the prime-encoding $\mathbf{X3C}$
reduction. -/
noncomputable def lemma9SlackInst (I : ExactThreeCoverInstance) : TropInst ℕ+ :=
  ⟨(List.range I.triples.length).flatMap (fun i ↦
      if hi : i < I.triples.length then
        let q := slackPrimePNat I.numElts i
        [x3cWeightPNat (I.triples[i]'hi) * q, q]
      else []),
    x3cTargetPNat (I.numElts + I.triples.length)⟩

lemma lemma9SlackInst_def (I : ExactThreeCoverInstance) :
    lemma9SlackInst I =
      ⟨(List.range I.triples.length).flatMap (fun i ↦
          if hi : i < I.triples.length then
            let q := slackPrimePNat I.numElts i
            [x3cWeightPNat (I.triples[i]'hi) * q, q]
          else []),
        x3cTargetPNat (I.numElts + I.triples.length)⟩ := rfl

private lemma split_pairs_prod :
    ∀ (pairs : List (ℕ+ × ℕ+)) (exps : List ℕ),
      exps.length = 2 * pairs.length →
      ∃ xs ys : List ℕ, xs.length = pairs.length ∧ ys.length = pairs.length ∧
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x)
          (pairs.flatMap fun p ↦ [p.1, p.2]) exps).prod =
          (List.zipWith (fun (p : ℕ+ × ℕ+) (xy : ℕ × ℕ) ↦
            (p.1 : ℕ) ^ xy.1 * (p.2 : ℕ) ^ xy.2) pairs (List.zip xs ys)).prod
  | [], [], _ => ⟨[], [], rfl, rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp [Nat.mul_add] at h
  | _ :: _, [_], h => by simp [Nat.mul_add] at h
  | p :: ps, x :: y :: es, h => by
    have h' : es.length = 2 * ps.length := by simp [Nat.mul_add] at h; omega
    obtain ⟨xs, ys, hxs, hys, heq⟩ := split_pairs_prod ps es h'
    refine ⟨x :: xs, y :: ys, by simp [hxs], by simp [hys], ?_⟩
    simp [List.flatMap_cons, List.zipWith_cons_cons, heq, mul_assoc]

private lemma build_pairs_prod :
    ∀ (pairs : List (ℕ+ × ℕ+)) (xs ys : List ℕ),
      xs.length = pairs.length → ys.length = pairs.length →
      ∃ exps : List ℕ, exps.length = (pairs.flatMap fun p ↦ [p.1, p.2]).length ∧
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x)
          (pairs.flatMap fun p ↦ [p.1, p.2]) exps).prod =
          (List.zipWith (fun (p : ℕ+ × ℕ+) (xy : ℕ × ℕ) ↦
            (p.1 : ℕ) ^ xy.1 * (p.2 : ℕ) ^ xy.2) pairs (List.zip xs ys)).prod
  | [], [], [], _, _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, _, hx, _ => by simp at hx
  | [], _, _ :: _, _, hy => by simp at hy
  | _ :: _, [], _, hx, _ => by simp at hx
  | _ :: _, _, [], _, hy => by simp at hy
  | p :: ps, x :: xs, y :: ys, hx, hy => by
    obtain ⟨es, hes, heq⟩ := build_pairs_prod ps xs ys (by simpa using hx) (by simpa using hy)
    refine ⟨x :: y :: es, by simp [hes], ?_⟩
    simp [List.flatMap_cons, List.zipWith_cons_cons, heq, mul_assoc]

private lemma slack_pair_rearrange :
    ∀ (ws : List ℕ+) (qs : List ℕ+) (xs ys : List ℕ),
      qs.length = ws.length → xs.length = ws.length → ys.length = ws.length →
      (List.zipWith (fun (p : ℕ+ × ℕ+) (xy : ℕ × ℕ) ↦
          (p.1 : ℕ) ^ xy.1 * (p.2 : ℕ) ^ xy.2)
          (List.zipWith (fun w q ↦ (w * q, q)) ws qs) (List.zip xs ys)).prod =
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) ws xs).prod *
          (List.zipWith (fun (q : ℕ+) z ↦ (q : ℕ) ^ z) qs (List.zipWith (· + ·) xs ys)).prod
  | [], [], [], [], _, _, _ => by simp
  | _ :: _, [], _, _, hq, _, _ => by simp at hq
  | _ :: _, _ :: _, [], _, _, hx, _ => by simp at hx
  | _ :: _, _ :: _, _ :: _, [], _, _, hy => by simp at hy
  | [], _ :: _, _, _, hq, _, _ => by simp at hq
  | [], [], _ :: _, _, _, hx, _ => by simp at hx
  | [], [], [], _ :: _, _, _, hy => by simp at hy
  | w :: ws, q :: qs, x :: xs, y :: ys, hq, hx, hy => by
    have ih := slack_pair_rearrange ws qs xs ys
      (by simpa using hq) (by simpa using hx) (by simpa using hy)
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.prod_cons, PNat.mul_coe,
      mul_pow, pow_add, ih]
    ring

private lemma prod_zipWith_pow_ne_zero (ws : List ℕ+) (zs : List ℕ) :
    (List.zipWith (fun (w : ℕ+) z ↦ (w : ℕ) ^ z) ws zs).prod ≠ 0 := by
  induction ws generalizing zs with
  | nil => simp
  | cons w ws ih =>
    cases zs with
    | nil => simp
    | cons z zs =>
      simp only [List.zipWith_cons_cons, List.prod_cons]
      exact Nat.mul_ne_zero (pow_ne_zero _ w.pos.ne') (ih zs)

private lemma factorization_prod_zipWith_eq_zero {p : ℕ} (ws : List ℕ+) (zs : List ℕ)
    (hf : ∀ w ∈ ws, (w : ℕ).factorization p = 0) :
    (List.zipWith (fun (w : ℕ+) z ↦ (w : ℕ) ^ z) ws zs).prod.factorization p = 0 := by
  induction ws generalizing zs with
  | nil => simp
  | cons w ws ih =>
    cases zs with
    | nil => simp
    | cons z zs =>
      simp only [List.zipWith_cons_cons, List.prod_cons]
      rw [Nat.factorization_mul (pow_ne_zero _ w.pos.ne') (prod_zipWith_pow_ne_zero ws zs),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        hf w List.mem_cons_self, mul_zero, zero_add,
        ih zs (fun u hu ↦ hf u (List.mem_cons_of_mem _ hu))]

private lemma factorization_slack_prod (m n : ℕ) (zs : List ℕ) (hzs : zs.length = n)
    {i : ℕ} (hi : i < n) :
    (List.zipWith (fun (q : ℕ+) z ↦ (q : ℕ) ^ z)
        ((List.range n).map (slackPrimePNat m)) zs).prod.factorization
        (Nat.nth Nat.Prime (m + i)) = zs[i]'(hzs ▸ hi) := by
  have hgen : ∀ (k : ℕ) (zs : List ℕ) (hkz : zs.length = k) (base : ℕ),
      (List.zipWith (fun (q : ℕ+) z ↦ (q : ℕ) ^ z)
        ((List.range k).map (fun r ↦ slackPrimePNat (m + base) r)) zs).prod.factorization
        (Nat.nth Nat.Prime (m + i)) =
        if h : base ≤ i ∧ i < base + k then zs[i - base]'(by omega) else 0 := by
    intro k
    induction k with
    | zero => intro zs _ base; simp
    | succ k ih =>
      intro zs hkz base
      cases zs with
      | nil => simp at hkz
      | cons z zs' =>
        have hkz' : zs'.length = k := by simpa using hkz
        have hmap : (List.range (k + 1)).map (fun r ↦ slackPrimePNat (m + base) r) =
            slackPrimePNat (m + base) 0 ::
              (List.range k).map (fun r ↦ slackPrimePNat (m + (base + 1)) r) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 2; ext r; apply PNat.eq; dsimp [slackPrimePNat]; congr 1; omega
        rw [hmap, List.zipWith_cons_cons, List.prod_cons,
          Nat.factorization_mul (pow_ne_zero _ (slackPrimePNat _ _).pos.ne')
            (prod_zipWith_pow_ne_zero _ _),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          ih zs' hkz' (base + 1)]
        have hp0 : ((slackPrimePNat (m + base) 0 : ℕ).factorization
            (Nat.nth Nat.Prime (m + i))) = if base = i then 1 else 0 := by
          dsimp [slackPrimePNat]
          change (Nat.nth Nat.Prime (m + base + 0)).factorization (Nat.nth Nat.Prime (m + i)) =
            if base = i then 1 else 0
          rw [Nat.add_zero, (Nat.prime_nth_prime (m + base)).factorization, Finsupp.single_apply]
          have hinj : Nat.nth Nat.Prime (m + base) = Nat.nth Nat.Prime (m + i) ↔ base = i :=
            ⟨fun h ↦ by have := Nat.nth_injective Nat.infinite_setOfPred_prime h; omega,
              fun h ↦ by subst h; rfl⟩
          simp only [hinj]
        rw [hp0]
        by_cases hbi : base = i
        · subst hbi
          have hpos : base ≤ base ∧ base < base + (k + 1) := by omega
          simp [hpos]
        · rw [ite_eq_right hbi, mul_zero, zero_add]
          split_ifs with hcond1 hcond2
          · obtain ⟨d, hd⟩ : ∃ d, i - base = d + 1 := ⟨i - (base + 1), by omega⟩
            simp [hd, show i - (base + 1) = d by omega]
          · exfalso; omega
          · exfalso; omega
          · rfl
  have h0 := hgen n zs hzs 0
  simpa [hi] using h0

private lemma zipWith_pow_replicate_one_eq_prod (qs : List ℕ+) :
    (List.zipWith (fun (q : ℕ+) z ↦ (q : ℕ) ^ z) qs (List.replicate qs.length 1)).prod =
      (qs.map PNat.val).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp [List.replicate_succ, ih]

private lemma prod_list_eq_prod_range' {L : List ℕ} :
    L.prod = ∏ j ∈ Finset.range L.length, L.getD j 1 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, Finset.prod_range_succ', ih, mul_comm]
    rfl

private lemma factorization_x3cWeightPNat' {I : ExactThreeCoverInstance}
    (hI : I.IsWellFormed) {t : ExactThreeCoverTriple} (ht : t ∈ I.triples) (k : ℕ) :
    (x3cWeightPNat t : ℕ).factorization (Nat.nth Nat.Prime k) =
      if hk : k < I.numElts then if ⟨k, hk⟩ ∈ t.toFinset I.numElts then 1 else 0 else 0 := by
  have hwf := hI.2 t ht
  rw [x3cWeightPNat_val]
  have hp1 := Nat.prime_nth_prime t.a₁
  have hp2 := Nat.prime_nth_prime t.a₂
  have hp3 := Nat.prime_nth_prime t.a₃
  have hinj : ∀ a b, Nat.nth Nat.Prime a = Nat.nth Nat.Prime b ↔ a = b := fun a b ↦
    ⟨fun h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime h, congrArg _⟩
  have hne12 : t.a₁ ≠ t.a₂ := Nat.ne_of_lt hwf.1
  have hne23 : t.a₂ ≠ t.a₃ := Nat.ne_of_lt hwf.2.1
  have hne13 : t.a₁ ≠ t.a₃ := by have := hwf.1; have := hwf.2.1; omega
  rw [Nat.factorization_mul (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero) hp3.ne_zero,
    Nat.factorization_mul hp1.ne_zero hp2.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
    hp1.factorization, hp2.factorization, hp3.factorization, Finsupp.single_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [hinj]
  by_cases hk : k < I.numElts
  · simp only [hk, ↓reduceDIte, ExactThreeCoverTriple.mem_toFinset_iff]
    by_cases h1 : t.a₁ = k <;> by_cases h2 : t.a₂ = k <;> by_cases h3 : t.a₃ = k <;>
      simp [h1, h2, h3] <;> omega
  · simp only [hk, ↓reduceDIte]
    have h1 : t.a₁ ≠ k := fun h ↦ hk (h ▸ hwf.a₁_lt)
    have h2 : t.a₂ ≠ k := fun h ↦ hk (h ▸ hwf.a₂_lt)
    have h3 : t.a₃ ≠ k := fun h ↦ hk (h ▸ hwf.a₃_lt)
    simp [h1, h2, h3]

private lemma factorization_x3cWeightPNat_of_nonNth' (t : ExactThreeCoverTriple) {p : ℕ}
    (hp : ¬ ∃ k, Nat.nth Nat.Prime k = p) :
    (x3cWeightPNat t : ℕ).factorization p = 0 := by
  rw [x3cWeightPNat_val]
  have hp1 := Nat.prime_nth_prime t.a₁
  have hp2 := Nat.prime_nth_prime t.a₂
  have hp3 := Nat.prime_nth_prime t.a₃
  rw [Nat.factorization_mul (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero) hp3.ne_zero,
    Nat.factorization_mul hp1.ne_zero hp2.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
    hp1.factorization, hp2.factorization, hp3.factorization, Finsupp.single_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [show Nat.nth Nat.Prime t.a₁ ≠ p from fun h ↦ hp ⟨t.a₁, h⟩,
    show Nat.nth Nat.Prime t.a₂ ≠ p from fun h ↦ hp ⟨t.a₂, h⟩,
    show Nat.nth Nat.Prime t.a₃ ≠ p from fun h ↦ hp ⟨t.a₃, h⟩, ↓reduceIte, add_zero]

private lemma factorization_x3cTargetPNat' (n k : ℕ) :
    (x3cTargetPNat n : ℕ).factorization (Nat.nth Nat.Prime k) = if k < n then 1 else 0 := by
  rw [x3cTargetPNat_val, Nat.factorization_prod (fun i _ ↦ (Nat.prime_nth_prime i).ne_zero),
    Finset.sum_apply']
  have hterm : ∀ i, ((Nat.nth Nat.Prime i).factorization (Nat.nth Nat.Prime k)) =
      if i = k then 1 else 0 := fun i ↦ by
    rw [(Nat.prime_nth_prime i).factorization, Finsupp.single_apply]
    have hinj : Nat.nth Nat.Prime i = Nat.nth Nat.Prime k ↔ i = k :=
      ⟨fun h ↦ Nat.nth_injective Nat.infinite_setOfPred_prime h, congrArg _⟩
    simp only [hinj]
  simp_rw [hterm]
  by_cases hkn : k < n
  · simp [hkn, Finset.mem_range.mpr hkn]
  · simp [hkn]

private lemma factorization_zipWith_pow_eq' {I : ExactThreeCoverInstance} (hI : I.IsWellFormed)
    (exps : List ℕ) (hlen : exps.length = I.triples.length) (k : ℕ) (hk : k < I.numElts) :
    (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x)
        (I.triples.map x3cWeightPNat) exps).prod.factorization (Nat.nth Nat.Prime k) =
      ∑ j ∈ Finset.range I.triples.length,
        if hjt : j < I.triples.length then
          if ⟨k, hk⟩ ∈ (I.triples[j]'hjt).toFinset I.numElts then exps.getD j 0 else 0
        else 0 := by
  let L := List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) (I.triples.map x3cWeightPNat) exps
  have hLlen : L.length = I.triples.length := by simp [L, hlen]
  have hprod_fin : L.prod = ∏ j ∈ Finset.range I.triples.length, L.getD j 1 := by
    rw [← hLlen]; exact prod_list_eq_prod_range'
  rw [hprod_fin, Nat.factorization_prod fun j _ ↦ by
    by_cases hj : j < L.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hj' : j < I.triples.length := by omega
      simp [L, List.getElem_zipWith, (x3cWeightPNat _).pos.ne']
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : L.length ≤ j)]]
  rw [Finset.sum_apply']
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjt : j < I.triples.length := Finset.mem_range.mp hj
  have hjL : j < L.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
  simp only [L, List.getElem_zipWith, List.getElem_map, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul,
    factorization_x3cWeightPNat' hI (List.getElem_mem hjt) k, hk, ↓reduceDIte, hjt]
  split_ifs <;>
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < exps.length)]

/-- Exact soundness and completeness of the $2n$-weight slack-prime construction `lemma9SlackInst`
for nonempty canonical $\mathbf{X3C}$ instances. -/
theorem lemma9SlackInst_mem_pnatMulKP_iff (I : ExactThreeCoverInstance)
    (hcan : I.IsCanonical) :
    lemma9SlackInst I ∈ pnatMulKP ↔ I ∈ canonicalExactThreeCoverLanguage := by
  have hwf := hcan.1
  let n := I.triples.length
  let ws : List ℕ+ := I.triples.map x3cWeightPNat
  let qs : List ℕ+ := (List.range n).map (slackPrimePNat I.numElts)
  let pairs : List (ℕ+ × ℕ+) := List.zipWith (fun w q ↦ (w * q, q)) ws qs
  have hws_len : ws.length = n := by simp [ws, n]
  have hqs_len : qs.length = n := by simp [qs]
  have hpairs_len : pairs.length = n := by simp [pairs, hws_len, hqs_len]
  have hw_eq : (lemma9SlackInst I).weights = pairs.flatMap (fun p ↦ [p.1, p.2]) := by
    rw [lemma9SlackInst_def]; dsimp only
    have hpair_eq : pairs = (List.range n).map (fun i ↦
        if hi : i < n then
          (x3cWeightPNat (I.triples[i]'hi) * slackPrimePNat I.numElts i,
            slackPrimePNat I.numElts i)
        else (1, 1)) := by
      refine List.ext_getElem (by simp [hpairs_len]) fun i h1 h2 ↦ ?_
      have hi : i < n := by simpa [hpairs_len] using h1
      simp [pairs, ws, qs, hi]
    rw [hpair_eq, List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < n := List.mem_range.mp hi
    simp [hi', n]
  have hqs_prod : (qs.map PNat.val).prod =
      ∏ i ∈ Finset.range n, (slackPrimePNat I.numElts i : ℕ) := by
    have haux : ∀ k base, ((List.range k).map (fun r ↦
          (slackPrimePNat I.numElts (base + r) : ℕ))).prod =
        ∏ r ∈ Finset.range k, (slackPrimePNat I.numElts (base + r) : ℕ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro base
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ih base, Finset.prod_range_succ]
    have h0 := haux n 0
    simp only [Nat.zero_add] at h0
    simpa [qs, List.map_map, Function.comp_def] using h0
  have htarget_split : ((lemma9SlackInst I).target : ℕ) =
      (x3cTargetPNat I.numElts : ℕ) * (qs.map PNat.val).prod := by
    rw [lemma9SlackInst_def]; dsimp only
    rw [x3cTargetPNat_val, x3cTargetPNat_val, Finset.prod_range_add, hqs_prod]
    rfl
  have hx3c_iff : (⟨ws, x3cTargetPNat I.numElts⟩ : TropInst ℕ+) ∈ pnatMulSSP ↔
      I ∈ canonicalExactThreeCoverLanguage := by
    rw [mem_pnatMulSSP_iff, mem_canonicalExactThreeCoverLanguage_iff]; dsimp only [ws]
    constructor
    · rintro ⟨exps, hlen, h01, hprod⟩
      refine ⟨hcan, (Finset.filter (fun j ↦ exps.getD j 0 = 1)
        (Finset.range n)).image
          (fun j ↦ if hj : j < n then (I.triples[j]'hj).toFinset I.numElts else ∅),
        ?_, fun x ↦ ?_⟩
      · intro S hS; rcases Finset.mem_image.mp hS with ⟨j, hj, rfl⟩
        have hjt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        simp only [hjt, ↓reduceDIte]
        exact ExactThreeCoverInstance.mem_collection_iff.mpr
          ⟨I.triples[j]'hjt, List.getElem_mem hjt, rfl⟩
      · have hfac := congrArg (·.factorization (Nat.nth Nat.Prime x.1)) hprod
        rw [factorization_zipWith_pow_eq' hwf exps (by simpa using hlen) x.1 x.2,
          factorization_x3cTargetPNat', ite_eq_left x.2] at hfac
        have hsum1 : ∑ j ∈ Finset.range n,
            (if hjt : j < n then
              if x ∈ (I.triples[j]'hjt).toFinset I.numElts then exps.getD j 0 else 0
            else 0) =
            ((Finset.range n).filter fun j ↦
              if hjt : j < n then
                exps.getD j 0 = 1 ∧ x ∈ (I.triples[j]'hjt).toFinset I.numElts
              else False).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjt : j < n := Finset.mem_range.mp hj
          have hjx : j < exps.length := by simp only [List.length_map] at hlen; omega
          have hx1 : exps[j]'hjx ≤ 1 := h01 _ (List.getElem_mem hjx)
          have hget : exps.getD j 0 = exps[j]'hjx := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx]
          simp only [hjt, ↓reduceDIte]
          by_cases hmem : x ∈ (I.triples[j]'hjt).toFinset I.numElts
          · have hval : exps[j]'hjx = 0 ∨ exps[j]'hjx = 1 := by omega
            rcases hval with hzero | hone
            · rw [ite_eq_left hmem, hget, hzero]; rfl
            · rw [ite_eq_left hmem, hget, hone, ite_eq_left ⟨rfl, hmem⟩]
          · simp [hmem]
        rw [hsum1, Finset.card_eq_one] at hfac
        rcases hfac with ⟨j₀, hj₀⟩
        have hj₀_mem : j₀ ∈ (Finset.range n).filter fun j ↦
            if hjt : j < n then
              exps.getD j 0 = 1 ∧ x ∈ (I.triples[j]'hjt).toFinset I.numElts
            else False := by rw [hj₀]; exact Finset.mem_singleton_self j₀
        rcases Finset.mem_filter.mp hj₀_mem with ⟨hj₀r, hj₀p⟩
        have hj₀t : j₀ < n := Finset.mem_range.mp hj₀r
        simp only [hj₀t, ↓reduceDIte] at hj₀p
        refine ⟨(I.triples[j₀]'hj₀t).toFinset I.numElts, ⟨Finset.mem_image.mpr ⟨j₀,
          Finset.mem_filter.mpr ⟨hj₀r, hj₀p.1⟩, by simp [hj₀t]⟩, hj₀p.2⟩, ?_⟩
        rintro S ⟨hSC, hxS⟩
        rcases Finset.mem_image.mp hSC with ⟨j₁, hj₁f, rfl⟩
        rcases Finset.mem_filter.mp hj₁f with ⟨hj₁r, hj₁p⟩
        have hj₁t : j₁ < n := Finset.mem_range.mp hj₁r
        simp only [hj₁t, ↓reduceDIte] at hxS ⊢
        have hj₁_eq : j₁ = j₀ := by
          have hmem1 : j₁ ∈ (Finset.range n).filter fun j ↦
              if hjt : j < n then
                exps.getD j 0 = 1 ∧ x ∈ (I.triples[j]'hjt).toFinset I.numElts
              else False :=
            Finset.mem_filter.mpr ⟨hj₁r, by simp only [hj₁t, ↓reduceDIte]; exact ⟨hj₁p, hxS⟩⟩
          rw [hj₀] at hmem1; exact Finset.mem_singleton.mp hmem1
        subst hj₁_eq; rfl
    · rintro ⟨_, C, hsub, huniq⟩
      let exps : List ℕ := (List.range n).map fun j ↦
        if hjt : j < n then if (I.triples[j]'hjt).toFinset I.numElts ∈ C then 1 else 0 else 0
      refine ⟨exps, by simp [exps, n], fun z hz ↦ ?_, ?_⟩
      · simp only [exps, List.mem_map, List.mem_range] at hz
        rcases hz with ⟨j, _, rfl⟩
        split_ifs <;> omega
      · have hlen_e : exps.length = n := by simp [exps]
        have hprod_ne0 : (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x)
            (I.triples.map x3cWeightPNat) exps).prod ≠ 0 :=
          prod_zipWith_pow_ne_zero _ _
        refine Nat.eq_of_factorization_eq hprod_ne0 (x3cTargetPNat I.numElts).pos.ne' fun p ↦ ?_
        by_cases hp : ∃ k, Nat.nth Nat.Prime k = p
        · rcases hp with ⟨k, rfl⟩
          by_cases hk : k < I.numElts
          · rw [factorization_zipWith_pow_eq' hwf exps hlen_e k hk,
              factorization_x3cTargetPNat', ite_eq_left hk]
            obtain ⟨S, ⟨hSC, hkS⟩, hSuniq⟩ := huniq ⟨k, hk⟩
            rcases ExactThreeCoverInstance.mem_collection_iff.mp (hsub hSC) with ⟨t, ht, rfl⟩
            obtain ⟨j₀, hj₀t, rfl⟩ := List.getElem_of_mem ht
            have hj₀n : j₀ < n := hj₀t
            have hj₀e : exps.getD j₀ 0 = 1 := by
              simp [exps, List.getD_eq_getElem?_getD, hj₀n, hSC]
            have hsum_eq : ∑ j ∈ Finset.range n,
                (if hjt : j < n then
                  if ⟨k, hk⟩ ∈ (I.triples[j]'hjt).toFinset I.numElts then exps.getD j 0 else 0
                else 0) =
                ∑ j ∈ Finset.range n, if j = j₀ then 1 else 0 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjt : j < n := Finset.mem_range.mp hj
              by_cases hjj₀ : j = j₀
              · subst hjj₀
                simp only [hj₀n, ↓reduceDIte, hkS, ↓reduceIte]
                exact hj₀e
              · simp only [hjt, ↓reduceDIte, hjj₀, ↓reduceIte]
                by_cases hkj : ⟨k, hk⟩ ∈ (I.triples[j]'hjt).toFinset I.numElts
                · rw [ite_eq_left hkj]
                  by_cases hjC : (I.triples[j]'hjt).toFinset I.numElts ∈ C
                  · exfalso
                    have hSeq : (I.triples[j]'hjt).toFinset I.numElts =
                        (I.triples[j₀]'hj₀t).toFinset I.numElts := hSuniq _ ⟨hjC, hkj⟩
                    have hteq := ExactThreeCoverTriple.toFinset_injOn_wellFormed I.numElts
                      (hwf.2 _ (List.getElem_mem hjt)) (hwf.2 _ (List.getElem_mem hj₀t)) hSeq
                    exact hjj₀ ((List.Nodup.getElem_inj_iff hcan.nodup_triples).mp hteq)
                  · simp [exps, List.getD_eq_getElem?_getD, hjt, hjC]
                · simp [hkj]
            rw [hsum_eq]; simp [hj₀n]
          · rw [factorization_x3cTargetPNat', ite_eq_right hk]
            refine factorization_prod_zipWith_eq_zero _ _ fun w hw ↦ ?_
            rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
            rw [factorization_x3cWeightPNat' hwf ht k, dite_eq_right hk]
        · have ht0 : (x3cTargetPNat I.numElts : ℕ).factorization p = 0 := by
            rw [x3cTargetPNat_val,
              Nat.factorization_prod fun i _ ↦ (Nat.prime_nth_prime i).ne_zero,
              Finset.sum_apply']
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [(Nat.prime_nth_prime i).factorization, Finsupp.single_apply,
              ite_eq_right fun h ↦ hp ⟨i, h⟩]
          rw [ht0]
          refine factorization_prod_zipWith_eq_zero _ _ fun w hw ↦ ?_
          rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
          exact factorization_x3cWeightPNat_of_nonNth' t hp
  rw [← hx3c_iff, mem_pnatMulKP_iff, mem_pnatMulSSP_iff, hw_eq, htarget_split]
  dsimp only
  constructor
  · rintro ⟨exps, hlen, hprod⟩
    have hflat_len : (pairs.flatMap fun p ↦ [p.1, p.2]).length = 2 * pairs.length := by
      clear hlen hprod
      induction pairs with
      | nil => simp
      | cons _ ps ih => simp [List.flatMap_cons, ih, Nat.mul_add]
    obtain ⟨xs, ys, hxs, hys, hsplit⟩ := split_pairs_prod pairs exps (hlen.trans hflat_len)
    rw [hpairs_len] at hxs hys
    rw [hsplit, slack_pair_rearrange ws qs xs ys (hqs_len.trans hws_len.symm)
      (hxs.trans hws_len.symm) (hys.trans hws_len.symm)] at hprod
    let zs := List.zipWith (· + ·) xs ys
    have hzs_len : zs.length = n := by simp [zs, hxs, hys]
    have hzs_eq_one : ∀ i (hi : i < n), zs[i]'(hzs_len ▸ hi) = 1 := fun i hi ↦ by
      let p := Nat.nth Nat.Prime (I.numElts + i)
      have hfac := congrArg (·.factorization p) hprod
      have hw0 : (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) ws xs).prod.factorization p = 0 := by
        refine factorization_prod_zipWith_eq_zero ws xs fun w hw ↦ ?_
        rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
        have htwf := hwf.2 t ht
        rw [x3cWeightPNat_val,
          Nat.factorization_mul (Nat.mul_ne_zero (Nat.prime_nth_prime t.a₁).ne_zero
            (Nat.prime_nth_prime t.a₂).ne_zero) (Nat.prime_nth_prime t.a₃).ne_zero,
          Nat.factorization_mul (Nat.prime_nth_prime t.a₁).ne_zero
            (Nat.prime_nth_prime t.a₂).ne_zero,
          Finsupp.add_apply, Finsupp.add_apply,
          (Nat.prime_nth_prime t.a₁).factorization, (Nat.prime_nth_prime t.a₂).factorization,
          (Nat.prime_nth_prime t.a₃).factorization,
          Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
        have hne : ∀ a < I.numElts, Nat.nth Nat.Prime a ≠ p := fun a ha hEq ↦ by
          have := Nat.nth_injective Nat.infinite_setOfPred_prime hEq; omega
        simp [hne t.a₁ htwf.a₁_lt, hne t.a₂ htwf.a₂_lt, hne t.a₃ htwf.2.2]
      have ht0 : (x3cTargetPNat I.numElts : ℕ).factorization p = 0 := by
        rw [x3cTargetPNat_val, Nat.factorization_prod (fun j _ ↦ (Nat.prime_nth_prime j).ne_zero),
          Finset.sum_apply']
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjm : j < I.numElts := Finset.mem_range.mp hj
        rw [(Nat.prime_nth_prime j).factorization, Finsupp.single_apply,
          ite_eq_right fun hEq ↦ by
            have := Nat.nth_injective Nat.infinite_setOfPred_prime hEq; omega]
      have hq_lhs := factorization_slack_prod I.numElts n zs hzs_len hi
      have hq_rhs : (qs.map PNat.val).prod.factorization p = 1 := by
        rw [← zipWith_pow_replicate_one_eq_prod qs]
        have h1 := factorization_slack_prod I.numElts n (List.replicate n 1) (by simp) hi
        rw [show List.replicate qs.length 1 = List.replicate n 1 by rw [hqs_len]]
        simpa [qs, p] using h1
      have hqs_ne0 : (qs.map PNat.val).prod ≠ 0 := by
        rw [← zipWith_pow_replicate_one_eq_prod qs]
        exact prod_zipWith_pow_ne_zero qs _
      rw [Nat.factorization_mul (prod_zipWith_pow_ne_zero ws xs) (prod_zipWith_pow_ne_zero qs zs),
        Finsupp.add_apply, hw0, zero_add, hq_lhs,
        Nat.factorization_mul (x3cTargetPNat I.numElts).pos.ne' hqs_ne0,
        Finsupp.add_apply, ht0, zero_add, hq_rhs] at hfac
      exact hfac
    have hzs_rep : zs = List.replicate n 1 :=
      List.ext_getElem (by simp [hzs_len]) fun i h1 _ ↦ by
        simp [hzs_eq_one i (hzs_len ▸ h1)]
    have hx_le1 : ∀ x ∈ xs, x ≤ 1 := by
      intro x hx
      obtain ⟨i, hix, rfl⟩ := List.getElem_of_mem hx
      have hi : i < n := hxs ▸ hix
      have hz1 := hzs_eq_one i hi
      have hsum_xy : zs[i]'(hzs_len ▸ hi) = xs[i]'hix + ys[i]'(hys ▸ hi) := by
        simp [zs]
      omega
    have hqs_cancel : (List.zipWith (fun (q : ℕ+) z ↦ (q : ℕ) ^ z) qs zs).prod =
        (qs.map PNat.val).prod := by
      rw [hzs_rep, ← hqs_len]
      exact zipWith_pow_replicate_one_eq_prod qs
    rw [hqs_cancel] at hprod
    have hqs_pos : 0 < (qs.map PNat.val).prod := by
      rw [hqs_prod]
      exact Finset.prod_pos fun i _ ↦ (slackPrimePNat I.numElts i).pos
    exact ⟨xs, hxs.trans hws_len.symm, hx_le1, Nat.eq_of_mul_eq_mul_right hqs_pos hprod⟩
  · rintro ⟨xs, hxs_w, hx01, hws_prod⟩
    have hxs : xs.length = n := hxs_w.trans hws_len
    let ys := xs.map (1 - ·)
    have hys : ys.length = n := by simp [ys, hxs]
    obtain ⟨exps, hes, heq⟩ := build_pairs_prod pairs xs ys
      (hxs.trans hpairs_len.symm) (hys.trans hpairs_len.symm)
    refine ⟨exps, hes, ?_⟩
    rw [heq, slack_pair_rearrange ws qs xs ys (hqs_len.trans hws_len.symm)
      (hxs.trans hws_len.symm) (hys.trans hws_len.symm), hws_prod]
    have hzs_rep : List.zipWith (· + ·) xs ys = List.replicate qs.length 1 := by
      refine List.ext_getElem (by simp [ys, hxs, hqs_len]) fun i h1 _ ↦ ?_
      have hix : i < xs.length := by simpa [ys] using h1
      have hle : xs[i]'hix ≤ 1 := hx01 _ (List.getElem_mem hix)
      simp only [List.getElem_zipWith, ys, List.getElem_map, List.getElem_replicate]
      omega
    rw [hzs_rep, zipWith_pow_replicate_one_eq_prod]

/-- Semigroup-variant soundness and completeness of `lemma9SlackInst` (`hm : 0 < I.numElts`
ensures `target ≥ 2`, ruling out the zero-element empty subproduct). -/
theorem lemma9SlackInst_mem_pnatMulSemigroupKP_iff (I : ExactThreeCoverInstance)
    (hcan : I.IsCanonical) (hm : 0 < I.numElts) :
    lemma9SlackInst I ∈ pnatMulSemigroupKP ↔ I ∈ canonicalExactThreeCoverLanguage := by
  have ht2 : 2 ≤ ((lemma9SlackInst I).target : ℕ) := by
    rw [lemma9SlackInst_def]; dsimp only; rw [x3cTargetPNat_val]
    have hdvd : Nat.nth Nat.Prime 0 ∣
        ∏ i ∈ Finset.range (I.numElts + I.triples.length), Nat.nth Nat.Prime i :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
    have hpos : 0 < ∏ i ∈ Finset.range (I.numElts + I.triples.length), Nat.nth Nat.Prime i :=
      Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos
    exact (Nat.prime_nth_prime 0).two_le.trans (Nat.le_of_dvd hpos hdvd)
  exact (mem_pnatMulSemigroupKP_iff_pnatMulKP_of_two_le ht2).trans
    (lemma9SlackInst_mem_pnatMulKP_iff I hcan)

/-! ### Non-Commuting $2 \times 2$ Intended-Domain Separation Witnesses -/

private def w1Plus : MaxPlusMat 2 := ![![0, 1], ![2, 0]]
private def w2Plus : MaxPlusMat 2 := ![![1, 0], ![0, 2]]

/-- Tropical matrix multiplication on `MaxPlusMat 2` is non-commutative. -/
theorem exists_noncomm_maxPlusMat_two :
    ∃ A B : MaxPlusMat 2, mulMaxPlus A B ≠ mulMaxPlus B A := by
  refine ⟨w1Plus, w2Plus, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  have h1 : mulMaxPlus w1Plus w2Plus 0 0 = 1 := by decide
  have h2 : mulMaxPlus w2Plus w1Plus 0 0 = 2 := by decide
  omega

/-- Non-commuting $2 \times 2$ separation witness: there exist non-commuting generators
`W₁, W₂ : MaxPlusMat 2` and targets `C_yes, C_kp, C_no` such that:
1. `mulMaxPlus W₁ W₂ ≠ mulMaxPlus W₂ W₁`,
2. `⟨[W₁, W₂], C_yes⟩ ∈ sspMaxPlus 2`,
3. `⟨[W₁, W₂], C_kp⟩ ∈ kpMaxPlus 2 ∧ ⟨[W₁, W₂], C_kp⟩ ∉ sspMaxPlus 2`, and
4. `⟨[W₁, W₂], C_no⟩ ∉ kpMaxPlus 2`. -/
theorem exists_kpMaxPlus_not_sspMaxPlus :
    ∃ W₁ W₂ C_yes C_kp C_no : MaxPlusMat 2,
      mulMaxPlus W₁ W₂ ≠ mulMaxPlus W₂ W₁ ∧
        (⟨[W₁, W₂], C_yes⟩ : TropInst (MaxPlusMat 2)) ∈ sspMaxPlus 2 ∧
        (⟨[W₁, W₂], C_kp⟩ : TropInst (MaxPlusMat 2)) ∈ kpMaxPlus 2 ∧
        (⟨[W₁, W₂], C_kp⟩ : TropInst (MaxPlusMat 2)) ∉ sspMaxPlus 2 ∧
        (⟨[W₁, W₂], C_no⟩ : TropInst (MaxPlusMat 2)) ∉ kpMaxPlus 2 := by
  let C_yes : MaxPlusMat 2 := mulMaxPlus w1Plus w2Plus
  let C_kp : MaxPlusMat 2 := mulMaxPlus (powMaxPlus w1Plus 2) w2Plus
  let C_no : MaxPlusMat 2 := ![![0, 0], ![0, 0]]
  refine ⟨w1Plus, w2Plus, C_yes, C_kp, C_no, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h1 : mulMaxPlus w1Plus w2Plus 0 0 = 1 := by decide
    have h2 : mulMaxPlus w2Plus w1Plus 0 0 = 2 := by decide
    omega
  · rw [mem_sspMaxPlus_iff]
    exact ⟨[1, 1], rfl, by decide, rfl⟩
  · rw [mem_kpMaxPlus_iff]
    exact ⟨[2, 1], rfl, rfl⟩
  · rw [mem_sspMaxPlus_iff]
    rintro ⟨exps, hlen, h01, hev⟩
    rcases exps with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> simp at hlen
    have hx₁ : x₁ = 0 ∨ x₁ = 1 := by have := h01 x₁ List.mem_cons_self; omega
    have hx₂ : x₂ = 0 ∨ x₂ = 1 := by
      have := h01 x₂ (List.mem_cons_of_mem _ List.mem_cons_self); omega
    have hckp : C_kp 1 1 = 5 := by decide
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
    · simp at hev
    · simp only [evalSubprod_cons_zero, evalSubprod_singleton_pos _ _ _ (le_refl 1),
        powMaxPlus_one, Option.some.injEq] at hev
      have h11 := congrFun (congrFun hev 1) 1
      have hw2 : w2Plus 1 1 = 2 := by decide
      rw [h11, hckp] at hw2; omega
    · simp only [evalSubprod_cons_succ, evalSubprod_cons_zero, evalSubprod_nil,
        Option.some.injEq] at hev
      change w1Plus = C_kp at hev
      have h11 := congrFun (congrFun hev 1) 1
      have hw1 : w1Plus 1 1 = 0 := by decide
      omega
    · simp only [evalSubprod_cons_succ, evalSubprod_nil, Option.some.injEq] at hev
      have h11 := congrFun (congrFun hev 1) 1
      have hw12 : mulMaxPlus w1Plus w2Plus 1 1 = 2 := by decide
      change mulMaxPlus (powMaxPlus w1Plus 1) (powMaxPlus w2Plus 1) = C_kp at hev
      rw [powMaxPlus_one, powMaxPlus_one] at hev
      have h11' := congrFun (congrFun hev 1) 1
      rw [h11', hckp] at hw12; omega
  · rw [mem_kpMaxPlus_iff]
    rintro ⟨exps, hlen, hev⟩
    rcases exps with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> simp at hlen
    rcases Nat.eq_zero_or_pos x₁ with rfl | hx₁
    · rcases Nat.eq_zero_or_pos x₂ with rfl | hx₂
      · simp at hev
      · have hle := powMaxPlus_le_of_evalSubprod_eq_some (ws := [w1Plus, w2Plus]) (xs := [0, x₂])
          rfl hev 1 (by simp) (by simp) hx₂ 1 1
        change powMaxPlus w2Plus x₂ 1 1 ≤ C_no 1 1 at hle
        have hw2 : 2 ≤ powMaxPlus w2Plus x₂ 1 1 := by
          have hm := powMaxPlus_mono w2Plus (x := 1) (y := x₂) le_rfl hx₂ 1 1
          have : w2Plus 1 1 = 2 := by decide
          simpa [this] using hm
        have hc0 : C_no 1 1 = 0 := rfl
        omega
    · have hle := powMaxPlus_le_of_evalSubprod_eq_some (ws := [w1Plus, w2Plus]) (xs := [x₁, x₂])
        rfl hev 0 (by simp) (by simp) hx₁ 1 0
      change powMaxPlus w1Plus x₁ 1 0 ≤ C_no 1 0 at hle
      have hw1 : 2 ≤ powMaxPlus w1Plus x₁ 1 0 := by
        have hm := powMaxPlus_mono w1Plus (x := 1) (y := x₁) le_rfl hx₁ 1 0
        have : w1Plus 1 0 = 2 := by decide
        simpa [this] using hm
      have hc0 : C_no 1 0 = 0 := rfl
      omega

private def w1Times : MaxTimesMat 2 := ![![1, 2], ![4, 1]]
private def w2Times : MaxTimesMat 2 := ![![2, 1], ![1, 4]]

/-- Tropical matrix multiplication on `MaxTimesMat 2` is non-commutative. -/
theorem exists_noncomm_maxTimesMat_two :
    ∃ A B : MaxTimesMat 2, mulMaxTimes A B ≠ mulMaxTimes B A := by
  refine ⟨w1Times, w2Times, fun h ↦ ?_⟩
  have h00 := congrArg PNat.val (congrFun (congrFun h 0) 0)
  have h1 : (mulMaxTimes w1Times w2Times 0 0 : ℕ) = 2 := by decide
  have h2 : (mulMaxTimes w2Times w1Times 0 0 : ℕ) = 4 := by decide
  omega

/-- Non-commuting $2 \times 2$ separation witness for `MaxTimesMat 2`: there exist non-commuting
generators `W₁, W₂ : MaxTimesMat 2` and targets `C_yes, C_kp, C_no` such that:
1. `mulMaxTimes W₁ W₂ ≠ mulMaxTimes W₂ W₁`,
2. `⟨[W₁, W₂], C_yes⟩ ∈ sspMaxTimes 2`,
3. `⟨[W₁, W₂], C_kp⟩ ∈ kpMaxTimes 2 ∧ ⟨[W₁, W₂], C_kp⟩ ∉ sspMaxTimes 2`, and
4. `⟨[W₁, W₂], C_no⟩ ∉ kpMaxTimes 2`. -/
theorem exists_kpMaxTimes_not_sspMaxTimes :
    ∃ W₁ W₂ C_yes C_kp C_no : MaxTimesMat 2,
      mulMaxTimes W₁ W₂ ≠ mulMaxTimes W₂ W₁ ∧
        (⟨[W₁, W₂], C_yes⟩ : TropInst (MaxTimesMat 2)) ∈ sspMaxTimes 2 ∧
        (⟨[W₁, W₂], C_kp⟩ : TropInst (MaxTimesMat 2)) ∈ kpMaxTimes 2 ∧
        (⟨[W₁, W₂], C_kp⟩ : TropInst (MaxTimesMat 2)) ∉ sspMaxTimes 2 ∧
        (⟨[W₁, W₂], C_no⟩ : TropInst (MaxTimesMat 2)) ∉ kpMaxTimes 2 := by
  let C_yes : MaxTimesMat 2 := mulMaxTimes w1Times w2Times
  let C_kp : MaxTimesMat 2 := mulMaxTimes (powMaxTimes w1Times 2) w2Times
  let C_no : MaxTimesMat 2 := ![![1, 1], ![1, 1]]
  refine ⟨w1Times, w2Times, C_yes, C_kp, C_no, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg PNat.val (congrFun (congrFun h 0) 0)
    have h1 : (mulMaxTimes w1Times w2Times 0 0 : ℕ) = 2 := by decide
    have h2 : (mulMaxTimes w2Times w1Times 0 0 : ℕ) = 4 := by decide
    omega
  · rw [mem_sspMaxTimes_iff]
    exact ⟨[1, 1], rfl, by decide, rfl⟩
  · rw [mem_kpMaxTimes_iff]
    exact ⟨[2, 1], rfl, rfl⟩
  · rw [mem_sspMaxTimes_iff]
    rintro ⟨exps, hlen, h01, hev⟩
    rcases exps with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> simp at hlen
    have hx₁ : x₁ = 0 ∨ x₁ = 1 := by have := h01 x₁ List.mem_cons_self; omega
    have hx₂ : x₂ = 0 ∨ x₂ = 1 := by
      have := h01 x₂ (List.mem_cons_of_mem _ List.mem_cons_self); omega
    have hckp : (C_kp 1 1 : ℕ) = 32 := by decide
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
    · simp at hev
    · simp only [evalSubprod_cons_zero, evalSubprod_singleton_pos _ _ _ (le_refl 1),
        powMaxTimes_one, Option.some.injEq] at hev
      have h11 := congrArg PNat.val (congrFun (congrFun hev 1) 1)
      have hw2 : (w2Times 1 1 : ℕ) = 4 := by decide
      rw [h11, hckp] at hw2; omega
    · simp only [evalSubprod_cons_succ, evalSubprod_cons_zero, evalSubprod_nil,
        Option.some.injEq] at hev
      change w1Times = C_kp at hev
      have h11 := congrArg PNat.val (congrFun (congrFun hev 1) 1)
      have hw1 : (w1Times 1 1 : ℕ) = 1 := by decide
      omega
    · simp only [evalSubprod_cons_succ, evalSubprod_nil, Option.some.injEq] at hev
      have hw12 : (mulMaxTimes w1Times w2Times 1 1 : ℕ) = 4 := by decide
      change mulMaxTimes (powMaxTimes w1Times 1) (powMaxTimes w2Times 1) = C_kp at hev
      rw [powMaxTimes_one, powMaxTimes_one] at hev
      have h11 := congrArg PNat.val (congrFun (congrFun hev 1) 1)
      rw [h11, hckp] at hw12; omega
  · rw [mem_kpMaxTimes_iff]
    rintro ⟨exps, hlen, hev⟩
    rcases exps with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> simp at hlen
    rcases Nat.eq_zero_or_pos x₁ with rfl | hx₁
    · rcases Nat.eq_zero_or_pos x₂ with rfl | hx₂
      · simp at hev
      · have hle := (PNat.coe_le_coe _ _).mpr
          (powMaxTimes_le_of_evalSubprod_eq_some (ws := [w1Times, w2Times]) (xs := [0, x₂])
            rfl hev 1 (by simp) (by simp) hx₂ 1 1)
        change (powMaxTimes w2Times x₂ 1 1 : ℕ) ≤ (C_no 1 1 : ℕ) at hle
        have hw2 : 4 ≤ (powMaxTimes w2Times x₂ 1 1 : ℕ) := by
          have hm := (PNat.coe_le_coe _ _).mpr
            (powMaxTimes_mono w2Times (x := 1) (y := x₂) le_rfl hx₂ 1 1)
          have : (w2Times 1 1 : ℕ) = 4 := by decide
          simpa [this] using hm
        have hc0 : (C_no 1 1 : ℕ) = 1 := rfl
        omega
    · have hle := (PNat.coe_le_coe _ _).mpr
        (powMaxTimes_le_of_evalSubprod_eq_some (ws := [w1Times, w2Times]) (xs := [x₁, x₂])
          rfl hev 0 (by simp) (by simp) hx₁ 1 0)
      change (powMaxTimes w1Times x₁ 1 0 : ℕ) ≤ (C_no 1 0 : ℕ) at hle
      have hw1 : 4 ≤ (powMaxTimes w1Times x₁ 1 0 : ℕ) := by
        have hm := (PNat.coe_le_coe _ _).mpr
          (powMaxTimes_mono w1Times (x := 1) (y := x₁) le_rfl hx₁ 1 0)
        have : (w1Times 1 0 : ℕ) = 4 := by decide
        simpa [this] using hm
      have hc0 : (C_no 1 0 : ℕ) = 1 := rfl
      omega

end Papers.arxiv_2503_09983
