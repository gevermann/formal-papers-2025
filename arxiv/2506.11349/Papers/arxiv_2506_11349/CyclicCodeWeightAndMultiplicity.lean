module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Vega, Félix Hernández, "The
   Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two",
   arXiv:2506.11349, https://arxiv.org/abs/2506.11349, DOI:
   https://doi.org/10.1109/tit.2025.3639204. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11349.IrreducibleCyclicCode

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Weight Distribution and Symbol Multiplicities for Irreducible Cyclic Codes

Hamming weight distributions of irreducible cyclic codes $\mathcal{C}_N$ of dimension at most two
(Theorem 1) and symbol-multiplicity bounds for $\mathcal{C}_{q-1}$ (Remark 2).

## Source correspondence

* `GVegaIEEE25.tex`:
  - Theorem 1 (`\label{teoseis}`, lines 162–175): weight distributions for $u = 1$,
    $2 \le u < q + 1$, and $u = q + 1$ ($u = \gcd(q + 1, N)$).
  - Remark 2 (`\label{remtres}`, lines 201–227): symbol multiplicities
    $N(h, c_{q-1}(a)) \in \{0, 1, 2\}$ and existence of a symbol of multiplicity $2$.

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2506_11349

/-! ### Weight distribution of irreducible cyclic codes of dimension at most two (Theorem 1) -/

section TheoremOneWeightDistribution

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]

private lemma one_lt_card_field : 1 < Fintype.card F := Fintype.one_lt_card

private lemma sq_sub_one_pos {q : ℕ} (hq : 1 < q) : 0 < q ^ 2 - 1 := by
  have : 4 ≤ q ^ 2 := by nlinarith
  omega

private lemma prod_succ_sub_one {q : ℕ} (hq : 1 < q) : (q + 1) * (q - 1) = q ^ 2 - 1 := by
  zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma pow_add_mul_eq {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (r t : ℕ) : ζ ^ (r + n * t) = ζ ^ r := by
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private lemma pow_eq_pow_iff_modEq {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn_pos : 0 < n) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ a ≡ b [MOD n] := by
  rw [Nat.ModEq]; have hsplit : ∀ k : ℕ, ζ ^ k = ζ ^ (k % n) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k n, add_comm, pow_add_mul_eq hζ]
  rw [hsplit a, hsplit b]
  exact ⟨fun h ↦ hζ.pow_inj (Nat.mod_lt a hn_pos) (Nat.mod_lt b hn_pos) h, fun h ↦ by rw [h]⟩

private lemma charP_two_of_even_card {K : Type*} [Field K] [Fintype K]
    (heven : Even (Fintype.card K)) : CharP K 2 := by
  rcases FiniteField.card' K with ⟨p, hcharp, _, hp', hcard⟩; rw [hcard] at heven
  exact ringChar.of_eq ((CharP.eq K (ringChar.of_eq rfl) hcharp).trans ((Nat.prime_dvd_prime_iff_eq
    Nat.prime_two hp').mp (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp heven))).symm)

omit [Field F] [Algebra F E] in
private lemma charP_two_of_card_sq {q : ℕ} (hq2 : Fintype.card E = q ^ 2) (hq_even : Even q) :
    CharP E 2 := charP_two_of_even_card
  (by rcases hq_even with ⟨t, ht⟩; exact ⟨2 * t ^ 2, by rw [hq2, ht]; ring⟩)

omit [Field F] [Algebra F E] in
private lemma neg_one_pow_succ_card_eq_one (hq2 : Fintype.card E = Fintype.card F ^ 2) :
    (-1 : E) ^ (Fintype.card F + 1) = 1 := by
  rcases Nat.even_or_odd (Fintype.card F) with hq_even | hq_odd
  · have : CharP E 2 := charP_two_of_card_sq hq2 hq_even; rw [CharTwo.neg_eq, one_pow]
  · exact (hq_odd.add_odd odd_one).neg_one_pow

private lemma trace_eq_zero_iff_pow_sub_one_eq_neg_one
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {y : E} (hy : y ≠ 0) :
    Algebra.trace F E y = 0 ↔ y ^ (Fintype.card F - 1) = -1 := by
  have hq : 1 < Fintype.card F := one_lt_card_field
  rw [← map_eq_zero_iff (algebraMap F E) (RingHom.injective _), algebraMap_trace_eq hq2]
  have hpow : y ^ Fintype.card F = y ^ (Fintype.card F - 1) * y := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  exact ⟨fun h ↦ mul_right_cancel₀ hy
      (by rw [← hpow, neg_one_mul]; exact eq_neg_of_add_eq_zero_right h),
    fun h ↦ by rw [hpow, h, neg_one_mul, add_neg_cancel]⟩

private lemma eq_of_mul_modEq_of_lt {m c a b : ℕ} (hcop : Nat.Coprime m c)
    (hmod : c * a ≡ c * b [MOD m]) (ha : a < m) (hb : b < m) : a = b := by
  have hdvd : m ∣ c * (max a b - min a b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left c h)).mp hmod
    · rw [max_eq_left h, min_eq_right h, Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left c h)).mp hmod.symm
  have := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdvd) (by omega); omega

private lemma gcd_div_identities {q n N : ℕ} (hq : 1 < q) (hnN : n * N = q ^ 2 - 1) :
    let u := Nat.gcd (q + 1) N; let m := (q + 1) / u; let v := N / u; let d := n / m
    0 < u ∧ 0 < m ∧ 0 < v ∧ 0 < d ∧ 0 < n ∧ 0 < N ∧
      u * m = q + 1 ∧ u * v = N ∧ m * d = n ∧ v * d = q - 1 ∧ Nat.Coprime m v := by
  intro u m v d; have hq2_pos : 0 < q ^ 2 - 1 := sq_sub_one_pos hq
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hnN; omega
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hnN; omega
  have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left N (by omega)
  have hum : u * m = q + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left (q + 1) N)
  have huv : u * v = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right (q + 1) N)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hum; omega
  have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at huv; omega
  have hcop : Nat.Coprime m v := Nat.coprime_div_gcd_div_gcd hu_pos
  have hnv : n * v = m * (q - 1) := Nat.eq_of_mul_eq_mul_left hu_pos (by
    rw [show u * (n * v) = n * (u * v) by ring, huv, hnN, ← prod_succ_sub_one hq, ← hum]; ring)
  have hm_dvd_n : m ∣ n := hcop.dvd_of_dvd_mul_right ⟨q - 1, hnv⟩
  have hmd : m * d = n := Nat.mul_div_cancel' hm_dvd_n
  exact ⟨hu_pos, hm_pos, hv_pos, Nat.div_pos (Nat.le_of_dvd hn_pos hm_dvd_n) hm_pos, hn_pos,
    hN_pos, hum, huv, hmd, Nat.eq_of_mul_eq_mul_left hm_pos
      (by rw [show m * (v * d) = (m * d) * v by ring, hmd, hnv]), hcop⟩

private lemma card_filter_mod_eq {M u r₀ : ℕ} (hu_pos : 0 < u) (hu_dvd : u ∣ M) (hr₀ : r₀ < u) :
    #{j ∈ Finset.range M | j % u = r₀} = M / u := by
  have hud : u * (M / u) = M := Nat.mul_div_cancel' hu_dvd
  have heq : (Finset.range M).filter (fun j ↦ j % u = r₀) =
      (Finset.range (M / u)).image (fun t ↦ u * t + r₀) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨fun ⟨hjM, hjr⟩ ↦ ⟨j / u, Nat.lt_of_mul_lt_mul_left (a := u)
      (by have := Nat.div_add_mod j u; rw [hud]; omega),
      by have := Nat.div_add_mod j u; omega⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; refine ⟨?_, by rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr₀]⟩
    have : u * t + u ≤ M := by rw [← hud, ← Nat.mul_add_one]; exact Nat.mul_le_mul_left u ht
    omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  exact fun _ _ _ _ hab ↦ Nat.eq_of_mul_eq_mul_left hu_pos (Nat.add_right_cancel hab)

private lemma hammingNorm_traceCodeword_of_ne_zero [DecidableEq F] [DecidableEq E]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1))
    {N n : ℕ} (hnN : n * N = Fintype.card F ^ 2 - 1) {a : E} (ha : a ≠ 0) :
    let q := Fintype.card F; let u := Nat.gcd (q + 1) N; let m := (q + 1) / u; let d := n / m
    hammingNorm (traceCodeword F γ N n a) =
      if (a ^ (q - 1)) ^ m = (-1 : E) ^ m then n - d else n := by
  intro q u m d; have hq : 1 < q := one_lt_card_field
  have hγq : IsPrimitiveRoot γ (q ^ 2 - 1) := hγ
  obtain ⟨hu_pos, hm_pos, _, hd_pos, _, _, hum, huv, hmd, _, hcop⟩ := gcd_div_identities hq hnN
  set v := N / u; have hprod_q := prod_succ_sub_one hq
  have hγ_ne : γ ≠ 0 := hγ.ne_zero (sq_sub_one_pos hq).ne'
  obtain ⟨j, _, rfl⟩ := exists_pow_eq_of_isPrimitiveRoot (by rwa [hq2] : IsPrimitiveRoot γ _) ha
  have hzero_add : #{k : Fin n | traceCodeword F γ N n (γ ^ j) k = 0} +
      hammingNorm (traceCodeword F γ N n (γ ^ j)) = n := by
    simpa [CodingTheory.wordSymbolCount_eq_card_filter] using
      CodingTheory.wordSymbolCount_zero_add_hammingNorm (traceCodeword F γ N n (γ ^ j))
  let z : Fin m → E := fun s ↦ γ ^ ((q - 1) * (j + u * (s : ℕ)))
  have hzero_iff : ∀ k : Fin n, traceCodeword F γ N n (γ ^ j) k = 0 ↔
      z ⟨(v * (k : ℕ)) % m, Nat.mod_lt _ hm_pos⟩ = -1 := fun k ↦ by
    rw [traceCodeword_apply, trace_eq_zero_iff_pow_sub_one_eq_neg_one hq2
      (mul_ne_zero (pow_ne_zero _ hγ_ne) (pow_ne_zero _ hγ_ne)), ← pow_add, ← pow_mul]
    change γ ^ ((j + N * k.1) * (q - 1)) = -1 ↔ z ⟨(v * k.1) % m, _⟩ = -1
    dsimp only [z]
    rw [← pow_add_mul_eq hγq ((q - 1) * (j + u * ((v * k.1) % m))) ((v * k.1) / m)]
    refine iff_of_eq (congrArg (fun e ↦ γ ^ e = -1) ?_)
    rw [← huv,
      show (q ^ 2 - 1) * ((v * k.1) / m) = (q - 1) * u * (m * ((v * k.1) / m)) by
        rw [← hprod_q, ← hum]; ring,
      show (j + u * v * k.1) * (q - 1) = (q - 1) * j + (q - 1) * (u * (v * k.1)) by ring,
      show (q - 1) * (u * (v * k.1)) =
        (q - 1) * u * (m * ((v * k.1) / m)) + (q - 1) * u * ((v * k.1) % m) by
          rw [← mul_add, Nat.div_add_mod, mul_assoc]]; ring
  let mulVEquiv : Fin m ≃ Fin m := Equiv.ofBijective
    (fun r : Fin m ↦ (⟨(v * r.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h ↦
      Fin.ext (eq_of_mul_modEq_of_lt hcop (congrArg Fin.val h) r₁.2 r₂.2), rfl⟩)
  have hmod_mulV : ∀ (t : Fin d) (r : Fin m), (v * (m * t.1 + r.1)) % m = (mulVEquiv r).1 :=
    fun t r ↦ by
      change (v * (m * t.1 + r.1)) % m = (v * r.1) % m
      rw [show v * (m * t.1 + r.1) = m * (v * t.1) + v * r.1 by ring, Nat.mul_add_mod]
  let toIdx (p : Fin d × Fin m) : Fin n :=
    ⟨m * p.1.1 + p.2.1, lt_of_lt_of_le (Nat.add_lt_add_left p.2.2 _)
      ((Nat.mul_add_one m p.1.1).symm.le.trans ((Nat.mul_le_mul_left m p.1.2).trans_eq hmd))⟩
  have hcard_zeros : #{k : Fin n | traceCodeword F γ N n (γ ^ j) k = 0} =
      d * #{s : Fin m | z s = -1} := by
    rw [← Fintype.card_fin d, ← Finset.card_univ, ← Finset.card_product]; exact (Finset.card_bij
      (s := (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ.filter fun s : Fin m ↦ z s = -1))
      (t := Finset.univ.filter fun k : Fin n ↦ traceCodeword F γ N n (γ ^ j) k = 0)
      (fun p _ ↦ toIdx (p.1, mulVEquiv.symm p.2))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hzero_iff _).mpr (by
        have hr : (⟨(v * (toIdx (p.1, mulVEquiv.symm p.2)).1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
            p.2 :=
          (Fin.ext (hmod_mulV p.1 (mulVEquiv.symm p.2))).trans (mulVEquiv.apply_symm_apply _)
        rw [hr]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2)⟩)
      (fun p₁ _ p₂ _ h ↦ by
        have hv := congrArg Fin.val h; dsimp only [toIdx] at hv
        have hp2 : mulVEquiv.symm p₁.2 = mulVEquiv.symm p₂.2 := Fin.ext (by
          have := congrArg (· % m) hv; simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt] using this)
        rw [hp2] at hv
        exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos (Nat.add_right_cancel hv)))
          (mulVEquiv.symm.injective hp2))
      (fun k hk ↦ by
        have hk_eq : m * (k.1 / m) + k.1 % m = k.1 := Nat.div_add_mod k.1 m
        let t : Fin d := ⟨k.1 / m, Nat.div_lt_of_lt_mul (hmd.symm ▸ k.2)⟩
        let r : Fin m := ⟨k.1 % m, Nat.mod_lt k.1 hm_pos⟩
        have hr : (⟨(v * k.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = mulVEquiv r :=
          Fin.ext (by rw [← hk_eq]; exact hmod_mulV t r)
        refine ⟨(t, mulVEquiv r), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hr ▸ (hzero_iff k).mp (Finset.mem_filter.mp hk).2⟩⟩, ?_⟩
        rw [mulVEquiv.symm_apply_apply]; exact Fin.ext hk_eq)).symm
  have hz_inj : Function.Injective z := fun s₁ s₂ h ↦ by
    have hmod := (pow_eq_pow_iff_modEq hγq (sq_sub_one_pos hq) _ _).mp h
    rw [← hprod_q, mul_comm (q + 1) (q - 1)] at hmod
    have hmod1 : j + u * s₁.1 ≡ j + u * s₂.1 [MOD q + 1] :=
      Nat.ModEq.mul_left_cancel' (show q - 1 ≠ 0 by omega) hmod
    have hmod2 : u * s₁.1 ≡ u * s₂.1 [MOD u * m] := by
      rw [hum]; exact Nat.ModEq.add_left_cancel' j hmod1
    have hmod_m : s₁.1 ≡ s₂.1 [MOD m] := Nat.ModEq.mul_left_cancel' hu_pos.ne' hmod2
    rw [Nat.ModEq, Nat.mod_eq_of_lt s₁.2, Nat.mod_eq_of_lt s₂.2] at hmod_m; exact Fin.ext hmod_m
  have hz_pow : ∀ s : Fin m, (z s) ^ m = ((γ ^ j) ^ (q - 1)) ^ m := fun s ↦ by
    dsimp only [z]
    rw [← pow_mul, show (q - 1) * (j + u * s.1) * m =
      j * ((q - 1) * m) + (q ^ 2 - 1) * s.1 by rw [← hprod_q, ← hum]; ring,
      pow_add_mul_eq hγq, pow_mul, pow_mul]
  have hiff_exists : ((γ ^ j) ^ (q - 1)) ^ m = (-1 : E) ^ m ↔ ∃ s : Fin m, z s = -1 := by
    refine ⟨fun hpow_eq ↦ ?_, fun ⟨s, hs⟩ ↦ by rw [← hz_pow s, hs]⟩
    by_contra hno; push Not at hno; let P : E[X] := X ^ m - Polynomial.C ((-1 : E) ^ m)
    let Rset : Finset E := insert (-1 : E) (Finset.univ.image z)
    have hR_sub : Rset ⊆ P.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hm_pos _), Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact sub_self _
      · rcases Finset.mem_image.mp hx' with ⟨s, _, rfl⟩; rw [hz_pow s, hpow_eq, sub_self]
    have hle : Rset.card ≤ m := (Finset.card_le_card hR_sub).trans
      ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans (Polynomial.natDegree_X_pow_sub_C ((-1 : E) ^ m)).le))
    rw [Finset.card_insert_of_notMem (by simpa using hno),
      Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin] at hle; omega
  have hcard_s : #{s : Fin m | z s = -1} = if ∃ s : Fin m, z s = -1 then 1 else 0 := by
    split_ifs with hex
    · obtain ⟨s₀, hs₀⟩ := hex
      exact Finset.card_eq_one.mpr ⟨s₀, by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hs ↦ hz_inj (hs.trans hs₀.symm), fun hs ↦ hs ▸ hs₀⟩⟩
    · rw [Finset.filter_eq_empty_iff.mpr (fun s _ hs ↦ hex ⟨s, hs⟩), Finset.card_empty]
  rw [hcard_zeros, hcard_s] at hzero_add
  by_cases hpow : ((γ ^ j) ^ (q - 1)) ^ m = (-1 : E) ^ m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff_exists.mp hpow) h)] at hzero_add
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpow h)]; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff_exists.mpr h) hpow)] at hzero_add
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpow)]; omega

omit [Algebra F E] in
private lemma card_units_pow_eq_neg_one_pow [DecidableEq E]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {N : ℕ} :
    let q := Fintype.card F; let u := Nat.gcd (q + 1) N; let m := (q + 1) / u
    #{a ∈ (Finset.univ.erase (0 : E)) | (a ^ (q - 1)) ^ m = (-1 : E) ^ m} = (q ^ 2 - 1) / u := by
  intro q u m; have hq : 1 < q := one_lt_card_field
  have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left N (by omega); have : NeZero u := ⟨hu_pos.ne'⟩
  have hum : u * m = q + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left (q + 1) N)
  have hprod_q := prod_succ_sub_one hq
  have hu_dvd_q2 : u ∣ q ^ 2 - 1 := (Nat.gcd_dvd_left (q + 1) N).trans ⟨q - 1, hprod_q.symm⟩
  have hγ_ne : γ ≠ 0 := hγ.ne_zero (sq_sub_one_pos hq).ne'
  have hω : IsPrimitiveRoot (γ ^ ((q - 1) * m)) u :=
    hγ.pow (sq_sub_one_pos hq) (by rw [← hprod_q, ← hum]; ring)
  obtain ⟨r₀, hr₀_lt, hr₀_eq⟩ := hω.eq_pow_of_pow_eq_one
    (by rw [← pow_mul, mul_comm, hum]; exact neg_one_pow_succ_card_eq_one hq2)
  rw [← Finset.card_bij (s := (Finset.range (q ^ 2 - 1)).filter fun j ↦ j % u = r₀)
      (t := (Finset.univ.erase (0 : E)).filter fun a ↦ (a ^ (q - 1)) ^ m = (-1 : E) ^ m)
      (fun j _ ↦ γ ^ j) (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_univ,
          and_true] at hj ⊢
        refine ⟨pow_ne_zero j hγ_ne, ?_⟩
        rw [← pow_mul, ← pow_mul, show j * ((q - 1) * m) = ((q - 1) * m) * j by ring,
          pow_mul, ← hr₀_eq]
        exact (pow_eq_pow_iff_modEq hω hu_pos j r₀).mpr
          (by rw [Nat.ModEq, hj.2, Nat.mod_eq_of_lt hr₀_lt]))
      (fun _ hj₁ _ hj₂ h ↦ hγ.pow_inj
        (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1) h)
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_range] at ha ⊢
        obtain ⟨j, hj_lt, rfl⟩ := exists_pow_eq_of_isPrimitiveRoot (by rwa [hq2]) ha.1
        have hmod := (pow_eq_pow_iff_modEq hω hu_pos j r₀).mp
          (by rw [hr₀_eq, ← pow_mul, mul_comm ((q - 1) * m), pow_mul, pow_mul]; exact ha.2)
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt] at hmod; exact ⟨j, ⟨hq2 ▸ hj_lt, hmod⟩, rfl⟩),
    card_filter_mod_eq hu_pos hu_dvd_q2 hr₀_lt]

/-- **Theorem 1(A)** (`\cite[Theorem 7]{Vega1}`): if `gcd(q + 1, N) = 1`, every nonzero codeword
in `C_N` has Hamming weight `n * q / (q + 1)`. -/
theorem hammingNorm_traceCodeword_of_gcd_eq_one [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1) (hu : Nat.gcd (Fintype.card F + 1) N = 1)
    {a : E} (ha : a ≠ 0) :
    hammingNorm (traceCodeword F γ N n a) = n * Fintype.card F / (Fintype.card F + 1) := by
  classical
  set q := Fintype.card F; have hq : 1 < q := one_lt_card_field
  have h := hammingNorm_traceCodeword_of_ne_zero hq2 hγ hnN ha
  dsimp only at h; rw [hu, Nat.div_one] at h
  have hcond : (a ^ (q - 1)) ^ (q + 1) = (-1 : E) ^ (q + 1) := by
    rw [← pow_mul, mul_comm (q - 1), prod_succ_sub_one hq,
      ← hq2, FiniteField.pow_card_sub_one_eq_one a ha, neg_one_pow_succ_card_eq_one hq2]
  rw [ite_eq_left_iff.mpr (fun hnc ↦ absurd hcond hnc)] at h
  obtain ⟨d, rfl⟩ : (q + 1) ∣ n := (Nat.coprime_iff_gcd_eq_one.mpr hu).dvd_of_dvd_mul_right
    (by rw [hnN, ← prod_succ_sub_one hq]; exact dvd_mul_right _ _)
  rw [h, Nat.mul_div_cancel_left _ (Nat.succ_pos q),
    show (q + 1) * d * q = (q + 1) * (d * q) by ring, Nat.mul_div_cancel_left _ (Nat.succ_pos q),
    show (q + 1) * d = d * q + d by ring, Nat.add_sub_cancel]

/-- **Theorem 1(A)** (`\cite[Theorem 7]{Vega1}`): if `gcd(q + 1, N) = 1`, then `C_N` has
`F`-dimension `2`. -/
theorem finrank_irreducibleCyclicCode_of_gcd_eq_one
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1) (hu : Nat.gcd (Fintype.card F + 1) N = 1) :
    Module.finrank F (irreducibleCyclicCode F γ N n) = 2 := by
  classical
  set q := Fintype.card F; have hq : 1 < q := one_lt_card_field
  obtain ⟨_, _, _, hd_pos, _, _, _, _, hmd, _, _⟩ := gcd_div_identities hq hnN
  rw [hu, Nat.div_one] at hmd hd_pos
  have hinj : Function.Injective (TauCeti.cyclicEvalMap n (γ ^ N) (Algebra.trace F E)) := by
    rw [injective_iff_map_eq_zero]; intro a ha; by_contra ha_ne
    have hw := hammingNorm_traceCodeword_of_gcd_eq_one hq2 hγ hnN hu ha_ne
    rw [traceCodeword_eq_cyclicEvalMap, ha, hammingNorm_zero, ← hmd,
      show (q + 1) * (n / (q + 1)) * q = (q + 1) * ((n / (q + 1)) * q) by ring,
      Nat.mul_div_cancel_left _ (Nat.succ_pos q)] at hw
    nlinarith
  rw [irreducibleCyclicCode_def, LinearMap.finrank_range_of_inj hinj, finrank_eq_two hq2]

/-- **Theorem 1(A)** (`\cite[Theorem 7]{Vega1}`): weight distribution of `C_N` when
`gcd(q + 1, N) = 1`. -/
theorem weightDistribution_irreducibleCyclicCode_of_gcd_eq_one [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1) (hu : Nat.gcd (Fintype.card F + 1) N = 1) (w : ℕ) :
    Set.weightDistribution (irreducibleCyclicCode F γ N n : Set (Fin n → F)) w = if w = 0 then 1
      else if w = n * Fintype.card F / (Fintype.card F + 1) then Fintype.card F ^ 2 - 1
      else 0 := by
  classical
  have hweight : ∀ x ∈ (irreducibleCyclicCode F γ N n : Set (Fin n → F)), x ≠ 0 →
      hammingNorm x = n * Fintype.card F / (Fintype.card F + 1) := by
    rintro x hx hx0; rcases mem_irreducibleCyclicCode_iff.mp hx with ⟨a, rfl⟩
    exact hammingNorm_traceCodeword_of_gcd_eq_one hq2 hγ hnN hu
      (fun ha ↦ hx0 (by subst ha; ext k; simp))
  rw [TauCeti.weightDistribution_eq_of_constant_weight (Set.toFinite _)
    (irreducibleCyclicCode F γ N n).zero_mem hweight w, SetLike.coe_sort_coe,
    Nat.card_eq_fintype_card (α := irreducibleCyclicCode F γ N n),
    Module.card_eq_pow_finrank (K := F) (V := irreducibleCyclicCode F γ N n),
    finrank_irreducibleCyclicCode_of_gcd_eq_one hq2 hγ hnN hu]

private lemma two_le_div_gcd_of_lt {q N : ℕ} (hu_lt : Nat.gcd (q + 1) N < q + 1) :
    2 ≤ (q + 1) / Nat.gcd (q + 1) N := by
  have hum : Nat.gcd (q + 1) N * ((q + 1) / Nat.gcd (q + 1) N) = q + 1 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left (q + 1) N)
  by_contra h; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
    (by omega : (q + 1) / Nat.gcd (q + 1) N ≤ 1) with h0 | h1 <;> simp_all

/-- **Theorem 1(B)** (`\cite[Theorem 7]{Vega1}`): if `2 ≤ u` and `u < q + 1` where
`u = gcd(q + 1, N)`, then `C_N` has `F`-dimension `2`. -/
theorem finrank_irreducibleCyclicCode_of_two_le_gcd
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1) (hu_ge : 2 ≤ Nat.gcd (Fintype.card F + 1) N)
    (hu_lt : Nat.gcd (Fintype.card F + 1) N < Fintype.card F + 1) :
    Module.finrank F (irreducibleCyclicCode F γ N n) = 2 := by
  classical
  have _ := hu_ge; set q := Fintype.card F; set m := (q + 1) / Nat.gcd (q + 1) N
  obtain ⟨_, _, _, _, hn_pos, _, _, _, _, _, _⟩ := gcd_div_identities one_lt_card_field hnN
  have hm_ge : 2 ≤ m := two_le_div_gcd_of_lt hu_lt
  have hinj : Function.Injective (TauCeti.cyclicEvalMap n (γ ^ N) (Algebra.trace F E)) := by
    rw [injective_iff_map_eq_zero]; intro a ha; by_contra ha_ne
    have hw := hammingNorm_traceCodeword_of_ne_zero hq2 hγ hnN ha_ne
    dsimp only at hw; rw [traceCodeword_eq_cyclicEvalMap, ha, hammingNorm_zero] at hw
    have hdiv_le : n / m ≤ n / 2 := Nat.div_le_div_left hm_ge (by omega)
    dsimp only [q, m] at hdiv_le hw; split_ifs at hw <;> omega
  rw [irreducibleCyclicCode_def, LinearMap.finrank_range_of_inj hinj, finrank_eq_two hq2]

/-- **Theorem 1(B)** (`\cite[Theorem 7]{Vega1}`): exact weight distribution of `C_N` when
`2 ≤ u < q + 1` with `u = gcd(q + 1, N)`. -/
theorem weightDistribution_irreducibleCyclicCode_of_two_le_gcd [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1) (hu_ge : 2 ≤ Nat.gcd (Fintype.card F + 1) N)
    (hu_lt : Nat.gcd (Fintype.card F + 1) N < Fintype.card F + 1) (w : ℕ) :
    let q := Fintype.card F; let u := Nat.gcd (q + 1) N
    Set.weightDistribution (irreducibleCyclicCode F γ N n : Set (Fin n → F)) w = if w = 0 then 1
      else if w = n * (q + 1 - u) / (q + 1) then (q ^ 2 - 1) / u
      else if w = n then (q ^ 2 - 1) * (u - 1) / u
      else 0 := by
  classical
  have _ := hu_ge; intro q u; set m := (q + 1) / u; set d := n / m
  have hq : 1 < q := one_lt_card_field
  obtain ⟨hu_pos, _, _, hd_pos, hn_pos, _, hum, _, hmd, _, _⟩ := gcd_div_identities hq hnN
  have hm_ge : 2 ≤ m := two_le_div_gcd_of_lt hu_lt; have hd_lt : d < n := calc
    d = 1 * d := (one_mul d).symm
    _ < m * d := Nat.mul_lt_mul_of_pos_right (by omega) hd_pos
    _ = n := hmd
  have hw1_eq : n * (q + 1 - u) / (q + 1) = n - d := by
    rw [show n * (q + 1 - u) = (q + 1) * (n - d) by
      calc n * (q + 1 - u) = (m * d) * (u * (m - 1)) := by rw [hmd, ← hum, Nat.mul_sub_one]
        _ = (u * m) * ((m - 1) * d) := by ring
        _ = (q + 1) * (n - d) := by rw [hum, ← hmd, Nat.sub_one_mul],
      Nat.mul_div_cancel_left _ (Nat.succ_pos q)]
  have hinj : Function.Injective (traceCodeword F γ N n) := by
    rw [show traceCodeword F γ N n = ⇑(TauCeti.cyclicEvalMap n (γ ^ N) (Algebra.trace F E)) from
      funext fun a ↦ traceCodeword_eq_cyclicEvalMap F γ N n a, injective_iff_map_eq_zero]
    intro a ha; by_contra ha_ne; have hw := hammingNorm_traceCodeword_of_ne_zero hq2 hγ hnN ha_ne
    dsimp only at hw; rw [traceCodeword_eq_cyclicEvalMap, ha, hammingNorm_zero] at hw
    change 0 = if _ then n - d else n at hw; split_ifs at hw <;> omega
  have hfin : (irreducibleCyclicCode F γ N n : Set (Fin n → F)).Finite := Set.toFinite _
  rw [Set.weightDistribution_eq_card_filter hfin, ← Finset.card_bij
      (s := Finset.univ.filter fun a : E ↦ hammingNorm (traceCodeword F γ N n a) = w)
      (t := hfin.toFinset.filter fun c ↦ hammingNorm c = w)
      (fun (a : E) _ ↦ traceCodeword F γ N n a)
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
          SetLike.mem_coe] at ha ⊢
        exact ⟨traceCodeword_mem_irreducibleCyclicCode F γ N n a, ha⟩)
      (fun _ _ _ _ h ↦ hinj h) (fun c hc ↦ by
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
        rcases mem_irreducibleCyclicCode_iff.mp hc.1 with ⟨a, rfl⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩, rfl⟩)]
  have hzero_norm : hammingNorm (traceCodeword F γ N n 0) = 0 := by
    have : traceCodeword F γ N n 0 = 0 := by ext k; simp
    rw [this, hammingNorm_zero]
  have hcnt1 := card_units_pow_eq_neg_one_pow (N := N) hq2 hγ; dsimp only at hcnt1
  have hcnt2 : #{a ∈ (Finset.univ.erase (0 : E)) | (a ^ (q - 1)) ^ m ≠ (-1 : E) ^ m} =
      (q ^ 2 - 1) * (u - 1) / u := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.erase (0 : E)) (fun a : E ↦ (a ^ (q - 1)) ^ m = (-1 : E) ^ m)
    rw [hcnt1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq2] at hsum
    obtain ⟨t, ht⟩ : u ∣ q ^ 2 - 1 :=
      (Nat.gcd_dvd_left (q + 1) N).trans ⟨q - 1, (prod_succ_sub_one hq).symm⟩
    rw [ht, Nat.mul_div_cancel_left _ hu_pos] at hsum
    rw [ht, show u * t * (u - 1) = u * (t * (u - 1)) by ring, Nat.mul_div_cancel_left _ hu_pos]
    zify [show 1 ≤ u by omega, show 1 ≤ q ^ 2 by nlinarith] at hsum ⊢; nlinarith
  have hfilt_gen (P : E → Prop) [DecidablePred P]
      (hP : ∀ a : E, a ≠ 0 → (hammingNorm (traceCodeword F γ N n a) = w ↔ P a)) :
      #{a ∈ (Finset.univ.erase (0 : E)) | hammingNorm (traceCodeword F γ N n a) = w} =
        #{a ∈ (Finset.univ.erase (0 : E)) | P a} := by
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_congr_right (hP a)
  have hw_iff : ∀ a : E, a ≠ 0 → (hammingNorm (traceCodeword F γ N n a) = w ↔
      if (a ^ (q - 1)) ^ m = (-1 : E) ^ m then n - d = w else n = w) := fun a ha_ne ↦ by
    have hw := hammingNorm_traceCodeword_of_ne_zero hq2 hγ hnN ha_ne; dsimp only at hw; rw [hw]
    change (if _ then n - d else n) = w ↔ _; split_ifs <;> rfl
  rw [← Finset.insert_erase (Finset.mem_univ (0 : E)), Finset.filter_insert, hzero_norm]
  simp only [eq_comm (a := (0 : ℕ)) (b := w)]
  split_ifs with hw0 hw1 hwn
  · rw [Finset.card_insert_of_notMem (by simp), hfilt_gen (fun _ ↦ False) fun a ha ↦ by
        rw [hw_iff a ha]; split_ifs <;> simp [show n - d ≠ 0 by omega, hn_pos.ne', hw0],
      Finset.filter_false, Finset.card_empty]
  · rw [hfilt_gen (fun a ↦ (a ^ (q - 1)) ^ m = (-1 : E) ^ m) fun a ha ↦ by
        have : 0 < d := hd_pos
        rw [hw_iff a ha, hw1, hw1_eq]; split_ifs with h <;> simp [h]; omega, hcnt1]
  · rw [hfilt_gen (fun a ↦ (a ^ (q - 1)) ^ m ≠ (-1 : E) ^ m) fun a ha ↦ by
        have : 0 < d := hd_pos
        rw [hw_iff a ha, hwn]; split_ifs with h <;> simp [h]; omega, hcnt2]
  · rw [hfilt_gen (fun _ ↦ False) fun a ha ↦ by
        rw [hw_iff a ha]; have : n - d ≠ w := by rw [← hw1_eq]; exact Ne.symm hw1
        split_ifs <;> simp [this, Ne.symm hwn], Finset.filter_false, Finset.card_empty]

/-- **Theorem 1(B)** (`\cite[Theorem 7]{Vega1}`): minimum Hamming distance of `C_N` when
`2 ≤ u < q + 1` with `u = gcd(q + 1, N)`. -/
theorem hammingMinDist_irreducibleCyclicCode_of_two_le_gcd [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1) (hu_ge : 2 ≤ Nat.gcd (Fintype.card F + 1) N)
    (hu_lt : Nat.gcd (Fintype.card F + 1) N < Fintype.card F + 1) :
    Set.hammingMinDist (irreducibleCyclicCode F γ N n : Set (Fin n → F)) =
      n * (Fintype.card F + 1 - Nat.gcd (Fintype.card F + 1) N) / (Fintype.card F + 1) := by
  set q := Fintype.card F; set u := Nat.gcd (q + 1) N
  set m := (q + 1) / u; set d := n / m; set w₁ := n * (q + 1 - u) / (q + 1)
  have hq : 1 < q := one_lt_card_field
  obtain ⟨hu_pos, _, _, hd_pos, _, _, hum, _, hmd, _, _⟩ := gcd_div_identities hq hnN
  have hm_ge : 2 ≤ m := two_le_div_gcd_of_lt hu_lt; have hw1_pos : 0 < w₁ := Nat.div_pos (by
    rw [show n * (q + 1 - u) = (q + 1) * (d * (m - 1)) by
      calc n * (q + 1 - u) = (m * d) * (u * (m - 1)) := by rw [hmd, ← hum, Nat.mul_sub_one]
        _ = (q + 1) * (d * (m - 1)) := by rw [← hum]; ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hd_pos (by omega))) (Nat.succ_pos q)
  have hfin : (irreducibleCyclicCode F γ N n : Set (Fin n → F)).Finite := Set.toFinite _
  have hwd := weightDistribution_irreducibleCyclicCode_of_two_le_gcd hq2 hγ hnN hu_ge hu_lt w₁
  dsimp only at hwd; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw1_pos.ne'),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hwd
  obtain ⟨x₁, hx₁_mem, hx₁_w⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp (by
    rw [hwd]; exact (Nat.div_pos (Nat.le_of_dvd (sq_sub_one_pos hq)
      ((Nat.gcd_dvd_left (q + 1) N).trans ⟨q - 1, (prod_succ_sub_one hq).symm⟩)) hu_pos).ne')
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hx₁_w; omega
  refine le_antisymm (hx₁_w ▸ Set.hammingMinDist_le_hammingNorm
    (irreducibleCyclicCode F γ N n).zero_mem hx₁_mem hx₁_ne) ?_
  change w₁ ≤ (↑(irreducibleCyclicCode F γ N n).toAddSubgroup : Set (Fin n → F)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm (fun hbot ↦
    hx₁_ne ((Submodule.mem_bot F).mp ((SetLike.ext_iff.mp hbot x₁).mp hx₁_mem)))]
  intro x hx hx0; have hwd_x :=
    weightDistribution_irreducibleCyclicCode_of_two_le_gcd hq2 hγ hnN hu_ge hu_lt (hammingNorm x)
  dsimp only at hwd_x; have hne0 := (Set.weightDistribution_ne_zero_iff hfin).mpr ⟨x, hx, rfl⟩
  rw [hwd_x] at hne0; split_ifs at hne0 with h0 hw1' hwn'
  · exact absurd (hammingNorm_eq_zero.mp h0) hx0
  · exact hw1'.ge
  · rw [hwn']; exact Nat.div_le_of_le_mul
      ((Nat.mul_le_mul_left n (Nat.sub_le _ _)).trans_eq (mul_comm _ _))
  · exact absurd rfl hne0

omit [Fintype E] in
private lemma traceCodeword_eq_smul_pow_of_gcd_eq_succ
    {γ : E} {α : F} (hα : algebraMap F E α = γ ^ (Fintype.card F + 1))
    {N n : ℕ} (hu : Nat.gcd (Fintype.card F + 1) N = Fintype.card F + 1) (a : E) :
    traceCodeword F γ N n a =
      (Algebra.trace F E a) • (fun k : Fin n ↦ (α ^ (N / (Fintype.card F + 1))) ^ (k : ℕ)) := by
  have hβ_map : algebraMap F E (α ^ (N / (Fintype.card F + 1))) = γ ^ N := by
    rw [map_pow, hα, ← pow_mul, Nat.mul_div_cancel' (hu ▸ Nat.gcd_dvd_right _ N)]
  ext k; rw [Pi.smul_apply, smul_eq_mul, traceCodeword_apply, pow_mul, ← hβ_map, ← map_pow,
    mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- **Theorem 1(C)** (`\cite[Theorem 7]{Vega1}`): when `gcd(q + 1, N) = q + 1`, `C_N` is spanned
over `F` by `(α ^ (N / (q + 1)) ^ k)_{k=0}^{n-1}` and has `F`-dimension `1`. -/
theorem finrank_irreducibleCyclicCode_of_gcd_eq_succ
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1)
    (hu : Nat.gcd (Fintype.card F + 1) N = Fintype.card F + 1) :
    Module.finrank F (irreducibleCyclicCode F γ N n) = 1 := by
  have _ := hq2; have _ := hγ; set q := Fintype.card F
  obtain ⟨_, _, _, _, hn_pos, _, _, _, _, _, _⟩ := gcd_div_identities one_lt_card_field hnN
  let v₀ : Fin n → F := fun k ↦ (α ^ (N / (q + 1))) ^ (k : ℕ)
  rw [show irreducibleCyclicCode F γ N n = Submodule.span F ({v₀} : Set (Fin n → F)) by
    ext x; rw [mem_irreducibleCyclicCode_iff, Submodule.mem_span_singleton]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨Algebra.trace F E a,
      ha ▸ (traceCodeword_eq_smul_pow_of_gcd_eq_succ (n := n) hα hu a).symm⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨a, ha⟩ := FiniteField.trace_surjective (K := F) (L := E) c
    exact ⟨a, (traceCodeword_eq_smul_pow_of_gcd_eq_succ (n := n) hα hu a).trans (ha ▸ hc)⟩]
  exact finrank_span_singleton fun h0 ↦ by have := congrFun h0 ⟨0, hn_pos⟩; simp [v₀] at this

/-- **Theorem 1(C)** (`\cite[Theorem 7]{Vega1}`): when `gcd(q + 1, N) = q + 1`, every nonzero
codeword in `C_N` has Hamming weight `n`. -/
theorem hammingNorm_traceCodeword_of_gcd_eq_succ [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1)
    (hu : Nat.gcd (Fintype.card F + 1) N = Fintype.card F + 1)
    {a : E} (hca : traceCodeword F γ N n a ≠ 0) :
    hammingNorm (traceCodeword F γ N n a) = n := by
  have _ := hnN; set q := Fintype.card F; have hq : 1 < q := one_lt_card_field
  have hβ_ne : α ^ (N / (q + 1)) ≠ 0 :=
    pow_ne_zero _ ((isPrimitiveRoot_alpha hq2 hγ hα).ne_zero (by omega))
  have hcoord := traceCodeword_eq_smul_pow_of_gcd_eq_succ (n := n) hα hu a
  have htr_ne : Algebra.trace F E a ≠ 0 := fun h0 ↦ hca (by rw [hcoord, h0, zero_smul])
  rw [hammingNorm, Finset.filter_true_of_mem (fun k _ ↦ by
    rw [hcoord, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero htr_ne (pow_ne_zero _ hβ_ne)),
    Finset.card_univ, Fintype.card_fin]

/-- **Theorem 1(C)** (`\cite[Theorem 7]{Vega1}`): weight distribution of `C_N` when
`gcd(q + 1, N) = q + 1`. -/
theorem weightDistribution_irreducibleCyclicCode_of_gcd_eq_succ [DecidableEq F]
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {N n : ℕ}
    (hnN : n * N = Fintype.card F ^ 2 - 1)
    (hu : Nat.gcd (Fintype.card F + 1) N = Fintype.card F + 1) (w : ℕ) :
    Set.weightDistribution (irreducibleCyclicCode F γ N n : Set (Fin n → F)) w =
      if w = 0 then 1 else if w = n then Fintype.card F - 1 else 0 := by
  classical
  have hweight : ∀ x ∈ (irreducibleCyclicCode F γ N n : Set (Fin n → F)), x ≠ 0 →
      hammingNorm x = n := by
    rintro x hx hx0; rcases mem_irreducibleCyclicCode_iff.mp hx with ⟨a, rfl⟩
    exact hammingNorm_traceCodeword_of_gcd_eq_succ hq2 hγ hα hnN hu hx0
  rw [TauCeti.weightDistribution_eq_of_constant_weight (Set.toFinite _)
    (irreducibleCyclicCode F γ N n).zero_mem hweight w, SetLike.coe_sort_coe,
    Nat.card_eq_fintype_card (α := irreducibleCyclicCode F γ N n),
    Module.card_eq_pow_finrank (K := F),
    finrank_irreducibleCyclicCode_of_gcd_eq_succ hq2 hγ hα hnN hu, pow_one]

/-- **Theorem 1(C)** (`\cite[Theorem 7]{Vega1}`): when `gcd(q + 1, N) = q + 1`, `C_N` is
monomially equivalent to the repetition code `TauCeti.repetitionCode F (Fin n)`. -/
theorem isMonomialEquivalent_irreducibleCyclicCode_repetitionCode
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {N n : ℕ}
    (hu : Nat.gcd (Fintype.card F + 1) N = Fintype.card F + 1) :
    TauCeti.IsMonomialEquivalent (irreducibleCyclicCode F γ N n)
      (TauCeti.repetitionCode F (Fin n)) := by
  set q := Fintype.card F; have hq : 1 < q := one_lt_card_field; set β : F := α ^ (N / (q + 1))
  have hβ_ne : β ≠ 0 := pow_ne_zero _ ((isPrimitiveRoot_alpha hq2 hγ hα).ne_zero (by omega))
  let u_diag : Fin n → Fˣ := fun k ↦ Units.mk0 (β ^ (k : ℕ)) (pow_ne_zero _ hβ_ne)
  suffices hrep : TauCeti.IsMonomialEquivalent (TauCeti.repetitionCode F (Fin n))
      (irreducibleCyclicCode F γ N n) from hrep.symm
  rw [TauCeti.isMonomialEquivalent_iff]; refine ⟨u_diag, Equiv.refl (Fin n), ?_⟩
  ext x; rw [Submodule.mem_map, mem_irreducibleCyclicCode_iff]; constructor
  · rintro ⟨y, hy, rfl⟩; obtain ⟨c, rfl⟩ := (TauCeti.mem_repetitionCode F (Fin n)).mp hy
    obtain ⟨a, ha⟩ := FiniteField.trace_surjective (K := F) (L := E) c
    refine ⟨a, ?_⟩
    rw [traceCodeword_eq_smul_pow_of_gcd_eq_succ (n := n) hα hu a, ha]
    ext k; dsimp only [q, β, u_diag]; simp [mul_comm]
  · rintro ⟨a, rfl⟩
    refine ⟨Function.const (Fin n) (Algebra.trace F E a),
      (TauCeti.mem_repetitionCode F (Fin n)).mpr ⟨Algebra.trace F E a, rfl⟩, ?_⟩
    rw [traceCodeword_eq_smul_pow_of_gcd_eq_succ (n := n) hα hu a]
    ext k; dsimp only [q, β, u_diag]; simp [mul_comm]

/-! ### Symbol-multiplicity results for $\mathcal{C}_{q-1}$ (Remark 2) -/

private lemma trace_algebraMap_self (hq2 : Fintype.card E = Fintype.card F ^ 2) (e : F) :
    Algebra.trace F E (algebraMap F E e) = 2 * e := (algebraMap F E).injective (by
  rw [algebraMap_trace_eq hq2, ← map_pow, FiniteField.pow_card, ← two_mul, map_mul, map_ofNat])

private lemma card_filter_mod_two_eq {q : ℕ} (hq : 1 < q) (i : ℕ) :
    #{k : Fin (q + 1) | (2 * (k : ℕ)) % (q + 1) = i % (q + 1)} =
      if Even q then 1 else if Even i then 2 else 0 := by
  by_cases hq_even : Even q
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq_even h)]
    have hbij := (Fintype.bijective_iff_injective_and_card
      (fun k : Fin (q + 1) ↦ (⟨(2 * k.1) % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)))).mpr
      ⟨fun a b h ↦ Fin.ext (eq_of_mul_modEq_of_lt
        (hq_even.add_odd odd_one).coprime_two_left.symm (congrArg Fin.val h) a.2 b.2), rfl⟩
    obtain ⟨k₀, hk₀⟩ := hbij.2 ⟨i % (q + 1), Nat.mod_lt i (by omega)⟩
    exact Finset.card_eq_one.mpr ⟨k₀, by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk ↦ hbij.1 (hk₀.trans (Fin.ext hk.symm)).symm,
        fun hk ↦ hk ▸ congrArg Fin.val hk₀⟩⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq_even)]
    obtain ⟨s, hs⟩ := (Nat.not_even_iff_odd.mp hq_even).add_odd odd_one
    have hq1_eq : q + 1 = 2 * s := by omega
    split_ifs with hi_even
    · rcases hi_even with ⟨a, ha⟩; let t := a - s * (i / (2 * s))
      have hb : i = 2 * (s * (i / (2 * s))) + i % (2 * s) := by
        rw [← mul_assoc]; exact (Nat.div_add_mod i (2 * s)).symm
      have ht : i % (q + 1) = 2 * t := by have := congrArg (i % ·) hq1_eq; omega
      have ht_lt : t < s := by have := Nat.mod_lt i (by omega : 0 < q + 1); omega
      let k₁ : Fin (q + 1) := ⟨t, by omega⟩; let k₂ : Fin (q + 1) := ⟨t + s, by omega⟩
      rw [show (Finset.univ.filter fun k : Fin (q + 1) ↦
          (2 * (k : ℕ)) % (q + 1) = i % (q + 1)) = {k₁, k₂} by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; constructor
        · intro hk
          have hmod : (2 * k.1) % (2 * s) = 2 * t := by
            have hm := congrArg ((2 * k.1) % ·) hq1_eq.symm; rw [hm, hk, ht]
          rw [Nat.mul_mod_mul_left] at hmod; have hk_mod : k.1 % s = t := by omega
          have hdiv := Nat.div_add_mod k.1 s; have hk_lt : k.1 < 2 * s := by have := k.2; omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by by_contra hgt; nlinarith : k.1 / s ≤ 1)
            with h0 | h1
          · exact Or.inl (Fin.ext (by change k.1 = t; nlinarith))
          · exact Or.inr (Fin.ext (by change k.1 = t + s; nlinarith))
        · rintro (rfl | rfl)
          · dsimp [k₁]; rw [← ht, Nat.mod_eq_of_lt (Nat.mod_lt i (by omega))]
          · dsimp [k₂]; rw [show 2 * (t + s) = i % (q + 1) + (q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt i (by omega))],
        Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega)]
    · rw [Finset.filter_eq_empty_iff.mpr (fun k _ hk ↦ by
        have hm := congrArg ((2 * k.1) % ·) hq1_eq.symm; rw [Nat.mul_mod_mul_left] at hm
        have himod := congrArg (i % ·) hq1_eq.symm
        have heq_mod : 2 * (k.1 % s) = i % (2 * s) := hm.trans (hk.trans himod.symm)
        have hdiv := Nat.div_add_mod i (2 * s); rw [mul_assoc] at hdiv
        rcases Nat.not_even_iff_odd.mp hi_even with ⟨a, ha⟩; omega), Finset.card_empty]

/-- **Remark 2**: exact number of nonzero elements of `F` whose image lies in
`cyclotomicClass γ (q - 1) i`: `1` if `q` is even, `2` if `q` is odd and `i` is even, and `0` if
`q` is odd and `i` is odd. -/
theorem ncard_units_mem_cyclotomicClass
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) (i : ℕ) :
    {x : Fˣ | algebraMap F E (x : F) ∈ cyclotomicClass γ (Fintype.card F - 1) i}.ncard =
      if Even (Fintype.card F) then 1 else if Even i then 2 else 0 := by
  classical
  set q := Fintype.card F
  obtain ⟨hq, hγ', hq_sub_pos, hprod_q, hq_sub_dvd, hdiv⟩ := quad_cyclotomic_setup hq2 hγ
  have hγ_ne : γ ≠ 0 := hγ.ne_zero (sq_sub_one_pos hq).ne'
  have hmem_iff_mod : ∀ k : Fin (q + 1),
      γ ^ (i + (q - 1) * (k : ℕ)) ∈ Set.range (algebraMap F E) ↔
        (2 * (k : ℕ)) % (q + 1) = i % (q + 1) := fun k ↦ by
    rw [← TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap,
      show (γ ^ (i + (q - 1) * k.1)) ^ q =
        γ ^ (i + (q - 1) * k.1) * γ ^ ((q - 1) * (i + (q - 1) * k.1)) by
          rw [← pow_add, ← pow_mul]; congr 1; zify [show 1 ≤ q by omega]; ring,
      mul_eq_left₀ (pow_ne_zero _ hγ_ne), hγ.pow_eq_one_iff_dvd, ← hprod_q, mul_comm (q + 1),
      show ((q - 1) * (q + 1) ∣ (q - 1) * (i + (q - 1) * k.1)) ↔ (q + 1) ∣ i + (q - 1) * k.1 from
        ⟨Nat.dvd_of_mul_dvd_mul_left hq_sub_pos, Nat.mul_dvd_mul_left (q - 1)⟩,
      Nat.dvd_iff_mod_eq_zero]
    have hsum_mod : ((i + (q - 1) * k.1) + 2 * k.1) % (q + 1) = i % (q + 1) := by
      rw [show (i + (q - 1) * k.1) + 2 * k.1 = i + (q + 1) * k.1 by
        zify [show 1 ≤ q by omega]; ring, Nat.add_mul_mod_self_left]
    refine ⟨fun h0 ↦ by rw [← hsum_mod, Nat.add_mod, h0, zero_add, Nat.mod_mod], fun h2k ↦ ?_⟩
    have hmod0 := Nat.ModEq.add_right_cancel' (i % (q + 1)) (show
        (i + (q - 1) * k.1) % (q + 1) + i % (q + 1) ≡ 0 + i % (q + 1) [MOD q + 1] by
      rw [Nat.ModEq, zero_add, Nat.mod_mod, h2k.symm, ← Nat.add_mod, hsum_mod]; exact h2k.symm)
    rwa [Nat.ModEq, Nat.mod_mod, Nat.zero_mod] at hmod0
  let mid : Finset E := Finset.univ.filter fun y : E ↦
    y ∈ cyclotomicClass γ (q - 1) i ∧ y ∈ Set.range (algebraMap F E)
  rw [show {x : Fˣ | algebraMap F E (x : F) ∈ cyclotomicClass γ (q - 1) i}.ncard =
      #{x : Fˣ | algebraMap F E (x : F) ∈ cyclotomicClass γ (q - 1) i} by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp,
    Finset.card_bij (s := Finset.univ.filter fun x : Fˣ ↦
        algebraMap F E (x : F) ∈ cyclotomicClass γ (q - 1) i) (t := mid)
      (fun x _ ↦ algebraMap F E (x : F))
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, (x : F), rfl⟩)
      (fun _ _ _ _ h ↦ Units.ext ((algebraMap F E).injective h))
      (fun y hy ↦ by
        obtain ⟨hym, e, rfl⟩ := (Finset.mem_filter.mp hy).2
        exact ⟨Units.mk0 e (ne_zero_of_algebraMap_mem_cyclotomicClass hγ_ne hym),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hym⟩, rfl⟩),
    ← Finset.card_bij (s := Finset.univ.filter fun k : Fin (q + 1) ↦
        (2 * (k : ℕ)) % (q + 1) = i % (q + 1)) (t := mid)
      (fun k _ ↦ γ ^ (i + (q - 1) * (k : ℕ)))
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨k.1, rfl⟩, (hmem_iff_mod k).mpr (Finset.mem_filter.mp hk).2⟩)
      (fun k₁ _ k₂ _ h ↦ by
        have hprod_rev : (q - 1) * (q + 1) = q ^ 2 - 1 := hprod_q.symm ▸ mul_comm _ _
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq_sub_pos (hγ.pow_inj
          (hprod_rev ▸ Nat.mul_lt_mul_of_pos_left k₁.2 hq_sub_pos)
          (hprod_rev ▸ Nat.mul_lt_mul_of_pos_left k₂.2 hq_sub_pos)
          (mul_left_cancel₀ (pow_ne_zero i hγ_ne) (by simpa [pow_add] using h)))))
      (fun y hy ↦ by
        obtain ⟨hym, hyr⟩ := (Finset.mem_filter.mp hy).2
        rw [← mem_cyclotomicClassFinset_iff hγ' hq_sub_pos hq_sub_dvd,
          cyclotomicClassFinset_def, hdiv, Finset.mem_image] at hym
        rcases hym with ⟨k, hk_lt, rfl⟩; let kf : Fin (q + 1) := ⟨k, Finset.mem_range.mp hk_lt⟩
        exact ⟨kf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff_mod kf).mp hyr⟩, rfl⟩),
    card_filter_mod_two_eq hq i]

/-- **Remark 2**: exact symbol multiplicity `N(h, c_{q-1}(a)) ∈ {0, 1, 2}` for
`a ∈ cyclotomicClass γ (q - 1) i` and `h : F`, giving the three cases (`2`, `1`, or `0`). -/
theorem wordSymbolCount_traceCodeword_eq
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {i : ℕ} {a : E}
    (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) i) (h : F) :
    ((∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) i,
        r ∉ Set.range (algebraMap F E) ∧ Algebra.trace F E r = h) ∧
      CodingTheory.wordSymbolCount
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) h = 2) ∨
    ((¬ ∃ r ∈ cyclotomicClass γ (Fintype.card F - 1) i,
        r ∉ Set.range (algebraMap F E) ∧ Algebra.trace F E r = h) ∧
      (∃ e : Fˣ, algebraMap F E (e : F) ∈ cyclotomicClass γ (Fintype.card F - 1) i ∧
        Algebra.trace F E (algebraMap F E (e : F)) = h) ∧
      CodingTheory.wordSymbolCount
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) h = 1) ∨
    ((∀ r ∈ cyclotomicClass γ (Fintype.card F - 1) i, Algebra.trace F E r ≠ h) ∧
      CodingTheory.wordSymbolCount
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) h = 0) := by
  classical
  set q := Fintype.card F; obtain ⟨hq, _, _, _, _, _⟩ := quad_cyclotomic_setup hq2 hγ
  have hγ_ne : γ ≠ 0 := hγ.ne_zero (sq_sub_one_pos hq).ne'
  have ha_ne : a ≠ 0 := by rcases ha with ⟨j, rfl⟩; exact pow_ne_zero _ hγ_ne
  let S_h : Finset E :=
    Finset.univ.filter (fun r ↦ r ∈ cyclotomicClass γ (q - 1) i ∧ Algebra.trace F E r = h)
  have hcount_eq :
      CodingTheory.wordSymbolCount (traceCodeword F γ (q - 1) (q + 1) a) h = S_h.card := by
    rw [CodingTheory.wordSymbolCount_eq_card_filter]
    refine Finset.card_bij (fun k _ ↦ a * γ ^ ((q - 1) * (k : ℕ)))
      (fun k hk ↦ by
        simp only [S_h, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨(cyclotomicClass_eq_range_mul_pow hq2 hγ ha).symm ▸ ⟨k, rfl⟩, hk⟩)
      (fun _ _ _ _ h_eq ↦ injective_mul_pow_sub_one hq2 hγ ha_ne h_eq) (fun r hr ↦ ?_)
    simp only [S_h, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [cyclotomicClass_eq_range_mul_pow hq2 hγ ha] at hr
    rcases hr.1 with ⟨k, rfl⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩
  rw [hcount_eq]; have hcard_le_two : S_h.card ≤ 2 := by
    let P : E[X] :=
      X ^ 2 - Polynomial.C (algebraMap F E h) * X + Polynomial.C (algebraMap F E (α ^ i))
    have hP_monic : P.Monic := by dsimp only [P]; monicity!
    refine (Finset.card_le_card fun r hr ↦ ?_).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' P).trans (by dsimp only [P]; compute_degree!)))
    simp only [S_h, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_monic.ne_zero, Polynomial.IsRoot.def]
    have htr : r + r ^ q = algebraMap F E h := by rw [← algebraMap_trace_eq hq2, hr.2]
    have hnm : r * r ^ q = algebraMap F E (α ^ i) := by
      rw [← pow_succ', pow_succ_card_eq_of_mem_cyclotomicClass hq2 hγ hα hr.1]
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, ← htr, ← hnm]; ring
  by_cases htwo : ∃ r ∈ cyclotomicClass γ (q - 1) i,
      r ∉ Set.range (algebraMap F E) ∧ Algebra.trace F E r = h
  · left; refine ⟨htwo, ?_⟩; obtain ⟨r, hr_mem, hr_notMem, hr_tr⟩ := htwo
    have hrq_tr : Algebra.trace F E (r ^ q) = h := (algebraMap F E).injective (by
      rw [algebraMap_trace_eq hq2, ← pow_mul, ← sq, ← hq2, FiniteField.pow_card, add_comm,
        ← algebraMap_trace_eq hq2, hr_tr])
    have hne_rq : r ≠ r ^ q := fun h_eq ↦
      hr_notMem ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap r).mp h_eq.symm)
    have hge : 2 ≤ S_h.card := (Finset.card_pair hne_rq).symm.trans_le (Finset.card_le_card
      fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_mem, hr_tr⟩
        · rw [Finset.mem_singleton] at hx'; subst hx'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (frobenius_mem_cyclotomicClass_iff hq2 hγ i r).mp hr_mem, hrq_tr⟩)
    omega
  · right
    by_cases hone : ∃ e : Fˣ, algebraMap F E (e : F) ∈ cyclotomicClass γ (q - 1) i ∧
        Algebra.trace F E (algebraMap F E (e : F)) = h
    · left; refine ⟨htwo, hone, ?_⟩; obtain ⟨e, he_mem, he_tr⟩ := hone
      exact Finset.card_eq_one.mpr ⟨algebraMap F E (e : F), by
        ext r; simp only [S_h, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hr_mem, hr_tr⟩ ↦ ?_, fun hr ↦ hr ▸ ⟨he_mem, he_tr⟩⟩
        rcases (by by_contra hr_not; exact htwo ⟨r, hr_mem, hr_not, hr_tr⟩ :
            r ∈ Set.range (algebraMap F E)) with ⟨e', rfl⟩
        have he'_ne := ne_zero_of_algebraMap_mem_cyclotomicClass hγ_ne hr_mem
        rcases Nat.even_or_odd q with hq_even | hq_odd
        · have hncard := ncard_units_mem_cyclotomicClass hq2 hγ i
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq_even h), Set.ncard_eq_one] at hncard
          obtain ⟨u₀, hu₀⟩ := hncard; have hu1 : e ∈ ({u₀} : Set Fˣ) := hu₀ ▸ he_mem
          have hu2 : Units.mk0 e' he'_ne ∈ ({u₀} : Set Fˣ) := hu₀ ▸ hr_mem
          rw [Set.mem_singleton_iff] at hu1 hu2
          exact congrArg (fun u : Fˣ ↦ algebraMap F E (u : F)) (hu2.trans hu1.symm)
        · have h2e : (2 : F) * e' = (2 : F) * (e : F) := by
            rw [← trace_algebraMap_self hq2, ← trace_algebraMap_self hq2, hr_tr, he_tr]
          have htwo_ne : (2 : F) ≠ 0 := fun h2_zero ↦ by
            have hchar : ringChar F = 2 :=
              ((Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd h2_zero)).resolve_left
                (CharP.char_is_prime F (ringChar F)).ne_one
            have hdvd := ringChar.dvd (Nat.cast_card_eq_zero F); rw [hchar] at hdvd
            exact (Nat.not_even_iff_odd.mpr hq_odd) (even_iff_two_dvd.mpr hdvd)
          rw [mul_left_cancel₀ htwo_ne h2e]⟩
    · right
      have hnone : ∀ r ∈ cyclotomicClass γ (q - 1) i, Algebra.trace F E r ≠ h := fun r hm ht ↦ by
        by_cases hr_in : r ∈ Set.range (algebraMap F E)
        · rcases hr_in with ⟨e', rfl⟩
          exact hone ⟨Units.mk0 e' (ne_zero_of_algebraMap_mem_cyclotomicClass hγ_ne hm), hm, ht⟩
        · exact htwo ⟨r, hm, hr_in, ht⟩
      exact ⟨hnone, by
        dsimp only [S_h]
        rw [Finset.filter_eq_empty_iff.mpr (fun r _ hr ↦ hnone r hr.1 hr.2), Finset.card_empty]⟩

/-- **Remark 2**: in even characteristic `q`, `0` occurs once and every
nonzero symbol `h ≠ 0` occurs `0` or `2` times in `c_{q-1}(a)`. -/
theorem wordSymbolCount_traceCodeword_zero_of_even
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_even : Even (Fintype.card F))
    {i : ℕ} {a : E} (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) i) :
    CodingTheory.wordSymbolCount
        (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) 0 = 1 ∧
      ∀ h : F, h ≠ 0 →
        CodingTheory.wordSymbolCount
            (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) h ∈
          ({0, 2} : Set ℕ) := by
  set q := Fintype.card F; have : CharP E 2 := charP_two_of_card_sq hq2 hq_even
  have : CharP F 2 := charP_two_of_even_card hq_even
  have htr_self : ∀ e : F, Algebra.trace F E (algebraMap F E e) = 0 := fun e ↦ by
    rw [trace_algebraMap_self hq2, CharTwo.two_eq_zero, zero_mul]
  have hncard := ncard_units_mem_cyclotomicClass hq2 hγ i
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq_even h), Set.ncard_eq_one] at hncard
  obtain ⟨e₀, he₀⟩ := hncard
  have he₀_mem : algebraMap F E (e₀ : F) ∈ cyclotomicClass γ (q - 1) i :=
    show e₀ ∈ {x : Fˣ | algebraMap F E (x : F) ∈ cyclotomicClass γ (q - 1) i} from
      he₀.symm ▸ Set.mem_singleton e₀
  refine ⟨?_, fun h hh ↦ ?_⟩
  · rcases wordSymbolCount_traceCodeword_eq hq2 hγ hα ha 0 with
      ⟨⟨r, _, hr_not, hr_tr⟩, _⟩ | ⟨_, _, h1⟩ | ⟨hnone, _⟩
    · exfalso; have hr_ne : r ≠ 0 := fun h0 ↦ hr_not ⟨0, h0 ▸ map_zero _⟩
      have hpow_m1 := (trace_eq_zero_iff_pow_sub_one_eq_neg_one hq2 hr_ne).mp hr_tr
      rw [CharTwo.neg_eq] at hpow_m1; have hq : 1 < q := one_lt_card_field
      exact hr_not ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap r).mp (by
        calc r ^ q = r ^ (q - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ = r := by rw [hpow_m1, one_mul]))
    · exact h1
    · exact absurd (htr_self (e₀ : F)) (hnone _ he₀_mem)
  · rcases wordSymbolCount_traceCodeword_eq hq2 hγ hα ha h with
      ⟨_, h2⟩ | ⟨_, ⟨e, _, he_tr⟩, _⟩ | ⟨_, h0⟩
    · exact Or.inr h2
    · exact absurd (he_tr.symm.trans (htr_self (e : F))) hh
    · exact Or.inl h0

/-- **Remark 2**: in odd characteristic `q`, if a symbol `h : F` occurs once
in `c_{q-1}(a)` with `a ∈ cyclotomicClass γ (q - 1) i`, then `i` must be even. -/
theorem even_of_wordSymbolCount_traceCodeword_eq_one_of_odd
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) (hq_odd : Odd (Fintype.card F))
    {i : ℕ} {a : E} (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) i) {h : F}
    (hcnt : CodingTheory.wordSymbolCount
      (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) h = 1) :
    Even i := by
  rcases wordSymbolCount_traceCodeword_eq hq2 hγ hα ha h with
    ⟨_, h2⟩ | ⟨_, ⟨e, he_mem, _⟩, _⟩ | ⟨_, h0⟩
  · omega
  · have hpos : 0 <
        {x : Fˣ | algebraMap F E (x : F) ∈ cyclotomicClass γ (Fintype.card F - 1) i}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he_mem⟩
    rw [ncard_units_mem_cyclotomicClass hq2 hγ i,
      ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hq_odd))] at hpos
    split_ifs at hpos with hi_even <;> omega
  · omega

/-- **Remark 2**: every symbol `h : F` occurs at most `2` times in
`c_{q-1}(a)`. -/
theorem wordSymbolCount_traceCodeword_le_two
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {i : ℕ} {a : E}
    (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) i) (h : F) :
    CodingTheory.wordSymbolCount
      (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) h ≤ 2 := by
  rcases wordSymbolCount_traceCodeword_eq hq2 hγ hα ha h with ⟨_, h2⟩ | ⟨_, _, h1⟩ | ⟨_, h0⟩ <;>
    omega

/-- **Remark 2**: for every `a ∈ cyclotomicClass γ (q - 1) i`, there exists at
least one `u : F` occurring `2` times in `c_{q-1}(a)`. -/
theorem exists_wordSymbolCount_traceCodeword_eq_two
    (hq2 : Fintype.card E = Fintype.card F ^ 2) {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card F ^ 2 - 1)) {α : F}
    (hα : algebraMap F E α = γ ^ (Fintype.card F + 1)) {i : ℕ} {a : E}
    (ha : a ∈ cyclotomicClass γ (Fintype.card F - 1) i) :
    ∃ u : F, CodingTheory.wordSymbolCount
      (traceCodeword F γ (Fintype.card F - 1) (Fintype.card F + 1) a) u = 2 := by
  classical
  set q := Fintype.card F; have hq : 1 < q := one_lt_card_field
  let w := traceCodeword F γ (q - 1) (q + 1) a; by_contra hno2; push Not at hno2
  have hle1 : ∀ h : F, CodingTheory.wordSymbolCount w h ≤ 1 := fun h ↦ by
    have hle2 := wordSymbolCount_traceCodeword_le_two hq2 hγ hα ha h
    have hne2 := hno2 h; dsimp only [w, q] at hle2 hne2 ⊢; omega
  have hsum : ∑ h : F, CodingTheory.wordSymbolCount w h = q + 1 := by simp [q]
  rcases Nat.even_or_odd q with hq_even | hq_odd
  · obtain ⟨hz0, hnz⟩ := wordSymbolCount_traceCodeword_zero_of_even hq2 hγ hα hq_even ha
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
      Finset.sum_eq_zero fun h hh ↦ (hnz h (Finset.mem_erase.mp hh).1).resolve_right (hno2 h),
      hz0, add_zero] at hsum; omega
  · have hq_ge3 : 3 ≤ q := by rcases hq_odd with ⟨t, ht⟩; omega
    let H1 : Finset F :=
      (Finset.univ.filter fun x : Fˣ ↦ algebraMap F E (x : F) ∈ cyclotomicClass γ (q - 1) i).image
        (fun x : Fˣ ↦ Algebra.trace F E (algebraMap F E (x : F)))
    have hsum_le : ∑ h : F, CodingTheory.wordSymbolCount w h ≤ H1.card :=
      (Finset.sum_subset (Finset.subset_univ H1) fun h _ hhH ↦ by
        by_contra hne0
        have heq1 : CodingTheory.wordSymbolCount w h = 1 := by have := hle1 h; omega
        rcases wordSymbolCount_traceCodeword_eq hq2 hγ hα ha h with
          ⟨_, h2⟩ | ⟨_, ⟨e, he_mem, he_tr⟩, _⟩ | ⟨_, h0⟩
        · exact absurd h2 (by dsimp [w, q] at heq1; omega)
        · exact hhH (Finset.mem_image.mpr
            ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_mem⟩, he_tr⟩)
        · exact absurd h0 (by dsimp [w, q] at heq1; omega)).symm.trans_le
        ((Finset.sum_le_sum fun h _ ↦ hle1 h).trans_eq (by simp))
    have hH1_le : H1.card ≤ 2 := Finset.card_image_le.trans (by
      have hc := ncard_units_mem_cyclotomicClass hq2 hγ i
      have hset : ((Finset.univ.filter fun x : Fˣ ↦
          algebraMap F E (x : F) ∈ cyclotomicClass γ (q - 1) i : Finset Fˣ) : Set Fˣ) =
          {x : Fˣ | algebraMap F E (x : F) ∈ cyclotomicClass γ (Fintype.card F - 1) i} := by
        ext x; simp [q]
      rw [← Set.ncard_coe_finset, hset, hc]; split_ifs <;> omega)
    omega

end TheoremOneWeightDistribution

end Papers.arxiv_2506_11349
