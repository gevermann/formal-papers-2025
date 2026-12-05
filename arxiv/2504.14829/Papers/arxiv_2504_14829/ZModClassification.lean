module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Amartya Goswami,
   "M-ideals: from Banach spaces to rings", arXiv:2504.14829, https://arxiv.org/abs/2504.14829v3,
   DOI: https://doi.org/10.1016/j.jpaa.2026.108389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Papers.arxiv_2504_14829.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Basic

/-!
# Classification of Essential Ideals and M-Ideals in `ZMod n` and Concrete Witnesses

Complete prime-factorization classification of essential two-sided ideals and ring `M`-ideals in
`ZMod n` (`n = ∏ i, p i ^ m i`), together with all concrete `ZMod` separation witnesses and
counterexamples in Blecher & Goswami, *M-ideals: from Banach spaces to rings*
(`arXiv:2504.14829v3`, `paper.tex`, lines 163–166, 201–205,
279–281, 306–308, 324–352, and 715–717).

## Main declarations

* `Papers.arxiv_2504_14829.zmodPrimePowIdeal`, `zmodPrimePowIdeal_le_iff`,
  `zmodPrimePowIdeal_eq_bot_iff`, `zmodPrimePowIdeal_eq_top_iff`, `zmodPrimePowIdeal_inf`,
  `zmodPrimePowIdeal_sup`: prime-power ideal lattice in `ZMod (∏ i, p i ^ m i)`.
* `Papers.arxiv_2504_14829.isEssential_zmodPrimePowIdeal_iff`,
  `isMIdeal_zmodPrimePowIdeal_iff`: characterizations of essential ideals and `M`-ideals in
  `ZMod (∏ i, p i ^ m i)`.
* `Papers.arxiv_2504_14829.isMaximal_zmodPrimePowIdeal_iff`, `jacobson_bot_zmod_prime_pow`:
  maximal ideals and Jacobson radical of `ZMod (∏ i, p i ^ m i)`.
* `Papers.arxiv_2504_14829.zmod_twelve_span_three_isMIdeal_not_isEssential_not_isAtom`,
  `zmod_twentyFour_jacobson_isMIdeal_not_isEssential`, `zmod_thirty_span_two_not_isMIdeal`,
  `zmod_nineHundred_mul_isMIdeal_not_isMIdeal`, `zmod_oneEighty_maximal_span_five_not_isMIdeal`,
  `zmod_oneEighty_jacobson_not_isMIdeal`, `zmod_twelve_mComplement_not_unique`: concrete witnesses
  in `ZMod 12`, `ZMod 24`, `ZMod 30`, `ZMod 180`, and `ZMod 900`.

## Source correspondence

* `Remark` (`arXiv:2504.14829v3`, lines 163–166 & 306–308):
  `zmod_twelve_span_three_isMIdeal_not_isEssential_not_isAtom`.
* `Remark` (`arXiv:2504.14829v3`, lines 201–205):
  `zmod_twentyFour_jacobson_isMIdeal_not_isEssential`.
* `Remark` (`arXiv:2504.14829v3`, lines 279–281): `zmod_thirty_span_two_not_isMIdeal`.
* `Theorem \ref{charzn}` (`arXiv:2504.14829v3`, lines 324–346):
  `isEssential_zmodPrimePowIdeal_iff`, `isMIdeal_zmodPrimePowIdeal_iff`.
* `Remark` (`arXiv:2504.14829v3`, lines 348–352): `zmod_nineHundred_mul_isMIdeal_not_isMIdeal`,
  `zmod_oneEighty_maximal_span_five_not_isMIdeal`, `zmod_oneEighty_jacobson_not_isMIdeal`.
* `Remark` (`arXiv:2504.14829v3`, lines 715–717): `zmod_twelve_mComplement_not_unique`.
-/

public section

namespace Papers.arxiv_2504_14829

open TwoSidedIdeal

/-! ### 1. Principal divisor ideals and prime-factorization lattice in `ZMod n` -/

section ZModLattice

private theorem asIdeal_span_singleton {R : Type*} [CommRing R] (x : R) :
    (span ({x} : Set R)).asIdeal = Ideal.span {x} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (mem_asIdeal.mpr (subset_span rfl))))
  have hle : span ({x} : Set R) ≤ (Ideal.span {x}).toTwoSided :=
    span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_toTwoSided.mpr (Ideal.subset_span rfl)))
  simpa using asIdeal.monotone hle

private theorem span_singleton_eq_toTwoSided {R : Type*} [CommRing R] (x : R) :
    span ({x} : Set R) = (Ideal.span {x}).toTwoSided :=
  asIdeal_injective (by simp [asIdeal_span_singleton])

private theorem span_singleton_mul_commRing {R : Type*} [CommRing R] (x y : R) :
    span ({x} : Set R) * span ({y} : Set R) = span ({x * y} : Set R) := by
  refine le_antisymm (mul_le.mpr fun u hu v hv ↦ ?_)
    (span_le.mpr (Set.singleton_subset_iff.mpr (mul_mem_mul (subset_span rfl) (subset_span rfl))))
  rw [span_singleton_eq_toTwoSided, Ideal.mem_toTwoSided, Ideal.mem_span_singleton] at hu hv ⊢
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩; exact ⟨a * b, by ring⟩

private theorem intCast_surjective_zmod : ∀ n : ℕ, Function.Surjective (Int.cast : ℤ → ZMod n)
  | 0, x => ⟨x, Int.cast_id⟩
  | _ + 1, x => ⟨x.val, by simp⟩

private theorem zmod_span_natCast_le_iff {n c d : ℕ} (hd : d ∣ n) :
    span ({(c : ZMod n)} : Set (ZMod n)) ≤ span ({(d : ZMod n)} : Set (ZMod n)) ↔ d ∣ c := by
  have hiso : span ({(c : ZMod n)} : Set (ZMod n)) ≤ span ({(d : ZMod n)} : Set (ZMod n)) ↔
      Ideal.span {(c : ZMod n)} ≤ Ideal.span {(d : ZMod n)} := by
    rw [← asIdeal_span_singleton, ← asIdeal_span_singleton]
    exact ⟨fun h ↦ asIdeal.monotone h, fun h x hx ↦ mem_asIdeal.mp (h (mem_asIdeal.mpr hx))⟩
  rw [hiso]
  refine ⟨fun hle ↦ ?_, fun ⟨q, hq⟩ ↦ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_span_singleton.mpr ⟨(q : ZMod n), by simp [hq]⟩))⟩
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))
  obtain ⟨k, rfl⟩ := intCast_surjective_zmod n x
  have hzero : (((d : ℤ) * k - (c : ℤ) : ℤ) : ZMod n) = 0 := by push_cast; rw [← hx, sub_self]
  have hndvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hzero
  have hddvd : (d : ℤ) ∣ (c : ℤ) := by
    simpa using dvd_sub (dvd_mul_right (d : ℤ) k) (dvd_trans (Int.ofNat_dvd.mpr hd) hndvd)
  exact Int.ofNat_dvd.mp hddvd

private theorem exists_dvd_eq_span_zmod {n : ℕ} (hn : 0 < n) (J : TwoSidedIdeal (ZMod n)) :
    ∃ g : ℕ, g ∣ n ∧ J = span ({(g : ZMod n)} : Set (ZMod n)) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hex : ∃ d : ℕ, 0 < d ∧ (d : ZMod n) ∈ J :=
    ⟨n, hn, by rw [ZMod.natCast_self]; exact J.zero_mem⟩
  let g := Nat.find hex
  have hg_pos : 0 < g := (Nat.find_spec hex).1
  have hg_mem : (g : ZMod n) ∈ J := (Nat.find_spec hex).2
  have hg_dvd_of_mem : ∀ a : ℕ, (a : ZMod n) ∈ J → g ∣ a := fun a ha ↦ by
    have hcast : ((g * (a / g) + a % g : ℕ) : ZMod n) = (a : ZMod n) :=
      congrArg Nat.cast (Nat.div_add_mod a g)
    push_cast at hcast
    have hr_mem : ((a % g : ℕ) : ZMod n) ∈ J := by
      rw [eq_sub_of_add_eq' hcast]; exact J.sub_mem ha (J.mul_mem_right _ _ hg_mem)
    by_cases hr0 : a % g = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · exact False.elim (Nat.find_min hex (Nat.mod_lt a hg_pos) ⟨Nat.pos_of_ne_zero hr0, hr_mem⟩)
  refine ⟨g, hg_dvd_of_mem n (by rw [ZMod.natCast_self]; exact J.zero_mem),
    le_antisymm (fun x hx ↦ ?_) (span_le.mpr (Set.singleton_subset_iff.mpr hg_mem))⟩
  obtain ⟨q, hq⟩ := hg_dvd_of_mem x.val (by rwa [ZMod.natCast_zmod_val])
  have hxeq : x = (g : ZMod n) * (q : ZMod n) := by rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]
  exact hxeq ▸ (span ({(g : ZMod n)} : Set (ZMod n))).mul_mem_right _ _ (subset_span rfl)

/-- In `ZMod (∏ i, p i ^ m i)`, the two-sided ideal generated by the prime-power product
`∏ i, p i ^ m' i`. -/
def zmodPrimePowIdeal {k : ℕ} (p m m' : Fin k → ℕ) :
    TwoSidedIdeal (ZMod (∏ i : Fin k, p i ^ m i)) :=
  span {((∏ i : Fin k, p i ^ m' i : ℕ) : ZMod (∏ i : Fin k, p i ^ m i))}

/-- Definitional expansion of `zmodPrimePowIdeal`. -/
theorem zmodPrimePowIdeal_def {k : ℕ} (p m m' : Fin k → ℕ) :
    zmodPrimePowIdeal p m m' =
      span {((∏ i : Fin k, p i ^ m' i : ℕ) : ZMod (∏ i : Fin k, p i ^ m i))} := by rfl

private theorem finset_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact Nat.mul_pos (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem nat_coprime_prod_right {ι : Type*} (s : Finset ι) (x : ℕ) (f : ι → ℕ)
    (hf : ∀ j ∈ s, Nat.Coprime x (f j)) : Nat.Coprime x (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul_right
      (ih fun t ht ↦ hf t (Finset.mem_insert_of_mem ht))

private theorem coprime_prime_pow_of_ne {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    {i j : Fin k} (hij : i ≠ j) (a b : ℕ) : Nat.Coprime (p i ^ a) (p j ^ b) :=
  ((hp i).coprime_iff_not_dvd.mpr fun hdvd ↦
    hpair hij (((hp j).dvd_iff_eq (hp i).ne_one).mp hdvd).symm).pow a b

private theorem prod_prime_pow_dvd_iff {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j)) (a b : Fin k → ℕ) :
    (∏ i : Fin k, p i ^ a i) ∣ (∏ i : Fin k, p i ^ b i) ↔ ∀ i : Fin k, a i ≤ b i := by
  refine ⟨fun hdvd i ↦ ?_, fun hle ↦ Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
    Nat.pow_dvd_pow (p i) (hle i)⟩
  have hd₂ : p i ^ a i ∣ p i ^ b i * ∏ j ∈ Finset.univ.erase i, p j ^ b j := by
    rw [Finset.mul_prod_erase Finset.univ (fun j ↦ p j ^ b j) (Finset.mem_univ i)]
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd
  have hcop := nat_coprime_prod_right (Finset.univ.erase i) (p i ^ a i) (fun j ↦ p j ^ b j)
    fun j hj ↦ coprime_prime_pow_of_ne hp hpair (Finset.ne_of_mem_erase hj).symm (a i) (b j)
  exact (Nat.pow_dvd_pow_iff_le_right (hp i).one_lt).mp (hcop.dvd_of_dvd_mul_right hd₂)

private theorem exists_eq_prod_prime_pow_of_dvd {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (m : Fin k → ℕ) (s : Finset (Fin k)) :
    ∀ {g : ℕ}, g ∣ (∏ i ∈ s, p i ^ m i) →
      ∃ a : Fin k → ℕ, (∀ i, a i ≤ m i) ∧ g = ∏ i ∈ s, p i ^ a i := by
  induction s using Finset.induction with
  | empty =>
    intro g hg; rw [Finset.prod_empty, Nat.dvd_one] at hg
    exact ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, by simp [hg]⟩
  | @insert i₀ s hi₀ ih =>
    intro g hg; rw [Finset.prod_insert hi₀] at hg
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hg
    obtain ⟨e, he_le, rfl⟩ := (Nat.dvd_prime_pow (hp i₀)).mp hd₁
    obtain ⟨a, ha_le, rfl⟩ := ih hd₂
    refine ⟨Function.update a i₀ e, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i₀
      · subst hj; simpa using he_le
      · simpa [hj] using ha_le j
    · rw [Finset.prod_insert hi₀, Function.update_self]
      exact congrArg (p i₀ ^ e * ·) (Finset.prod_congr rfl fun j hj ↦
        by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi₀)])

private theorem exists_zmodPrimePowIdeal_eq {k : ℕ} {p m : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (J : TwoSidedIdeal (ZMod (∏ i : Fin k, p i ^ m i))) :
    ∃ a : Fin k → ℕ, (∀ i, a i ≤ m i) ∧ J = zmodPrimePowIdeal p m a := by
  have hn_pos := finset_prod_pos Finset.univ (fun i ↦ p i ^ m i) fun i _ ↦ pow_pos (hp i).pos (m i)
  obtain ⟨g, hg_dvd, rfl⟩ := exists_dvd_eq_span_zmod hn_pos J
  obtain ⟨a, ha_le, rfl⟩ := exists_eq_prod_prime_pow_of_dvd hp m Finset.univ hg_dvd
  exact ⟨a, ha_le, rfl⟩

/-- Containment between prime-power ideals in `ZMod (∏ i, p i ^ m i)` reverses exponent order. -/
theorem zmodPrimePowIdeal_le_iff {k : ℕ} {p m a b : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j)) (hb : ∀ i, b i ≤ m i) :
    zmodPrimePowIdeal p m a ≤ zmodPrimePowIdeal p m b ↔ ∀ i : Fin k, b i ≤ a i := by
  rw [zmodPrimePowIdeal_def, zmodPrimePowIdeal_def,
    zmod_span_natCast_le_iff ((prod_prime_pow_dvd_iff hp hpair b m).mpr hb),
    prod_prime_pow_dvd_iff hp hpair]

/-- For exponent tuples bounded by `m`, `zmodPrimePowIdeal p m a = ⊥` holds if and only if
`a = m` pointwise. -/
theorem zmodPrimePowIdeal_eq_bot_iff {k : ℕ} {p m a : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j)) (ha : ∀ i, a i ≤ m i) :
    zmodPrimePowIdeal p m a = ⊥ ↔ ∀ i : Fin k, a i = m i := by
  have hbot : zmodPrimePowIdeal p m m = ⊥ := by
    rw [zmodPrimePowIdeal_def, ZMod.natCast_self]
    exact eq_bot_iff.mpr (span_le.mpr (Set.singleton_subset_iff.mpr (⊥ : TwoSidedIdeal _).zero_mem))
  rw [← hbot, le_antisymm_iff, zmodPrimePowIdeal_le_iff hp hpair (fun _ ↦ le_rfl),
    zmodPrimePowIdeal_le_iff hp hpair ha]
  exact ⟨fun ⟨h1, _⟩ i ↦ le_antisymm (ha i) (h1 i), fun h ↦ ⟨fun i ↦ (h i).ge, ha⟩⟩

/-- For exponent tuples bounded by `m`, `zmodPrimePowIdeal p m a = ⊤` holds if and only if
`a = 0` pointwise. -/
theorem zmodPrimePowIdeal_eq_top_iff {k : ℕ} {p m a : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j)) (ha : ∀ i, a i ≤ m i) :
    zmodPrimePowIdeal p m a = ⊤ ↔ ∀ i : Fin k, a i = 0 := by
  have htop : zmodPrimePowIdeal p m (fun _ ↦ 0) = ⊤ := by
    rw [zmodPrimePowIdeal_def]; simp only [pow_zero, Finset.prod_const_one, Nat.cast_one]
    exact (one_mem_iff _).mp (subset_span rfl)
  rw [← htop, le_antisymm_iff, zmodPrimePowIdeal_le_iff hp hpair (fun _ ↦ Nat.zero_le _),
    zmodPrimePowIdeal_le_iff hp hpair ha]
  exact ⟨fun ⟨_, h2⟩ i ↦ Nat.eq_zero_of_le_zero (h2 i),
    fun h ↦ ⟨fun _ ↦ Nat.zero_le _, fun i ↦ (h i).le⟩⟩

/-- Binary intersection of prime-power ideals in `ZMod (∏ i, p i ^ m i)` takes pointwise `max`
of exponents. -/
theorem zmodPrimePowIdeal_inf {k : ℕ} {p m a b : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (ha : ∀ i, a i ≤ m i) (hb : ∀ i, b i ≤ m i) :
    zmodPrimePowIdeal p m a ⊓ zmodPrimePowIdeal p m b =
      zmodPrimePowIdeal p m (fun i ↦ max (a i) (b i)) := by
  refine le_antisymm ?_ (le_inf
    ((zmodPrimePowIdeal_le_iff hp hpair ha).mpr fun i ↦ le_max_left _ _)
    ((zmodPrimePowIdeal_le_iff hp hpair hb).mpr fun i ↦ le_max_right _ _))
  obtain ⟨c, _, hEq⟩ := exists_zmodPrimePowIdeal_eq hp
    (zmodPrimePowIdeal p m a ⊓ zmodPrimePowIdeal p m b)
  rw [hEq]
  have hca := (zmodPrimePowIdeal_le_iff hp hpair ha).mp (hEq ▸ inf_le_left)
  have hcb := (zmodPrimePowIdeal_le_iff hp hpair hb).mp (hEq ▸ inf_le_right)
  exact (zmodPrimePowIdeal_le_iff hp hpair (fun i ↦ max_le (ha i) (hb i))).mpr
    fun i ↦ max_le (hca i) (hcb i)

/-- Binary join of prime-power ideals in `ZMod (∏ i, p i ^ m i)` takes pointwise `min` of
exponents. -/
theorem zmodPrimePowIdeal_sup {k : ℕ} {p m a b : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (ha : ∀ i, a i ≤ m i) (hb : ∀ i, b i ≤ m i) :
    zmodPrimePowIdeal p m a ⊔ zmodPrimePowIdeal p m b =
      zmodPrimePowIdeal p m (fun i ↦ min (a i) (b i)) := by
  refine le_antisymm
    (sup_le
      ((zmodPrimePowIdeal_le_iff hp hpair (fun i ↦ (min_le_left _ _).trans (ha i))).mpr
        fun i ↦ min_le_left _ _)
      ((zmodPrimePowIdeal_le_iff hp hpair (fun i ↦ (min_le_right _ _).trans (hb i))).mpr
        fun i ↦ min_le_right _ _)) ?_
  obtain ⟨c, hc, hEq⟩ := exists_zmodPrimePowIdeal_eq hp
    (zmodPrimePowIdeal p m a ⊔ zmodPrimePowIdeal p m b)
  rw [hEq]
  have hac := (zmodPrimePowIdeal_le_iff hp hpair hc).mp (hEq ▸ le_sup_left)
  have hbc := (zmodPrimePowIdeal_le_iff hp hpair hc).mp (hEq ▸ le_sup_right)
  exact (zmodPrimePowIdeal_le_iff hp hpair hc).mpr fun i ↦ le_min (hac i) (hbc i)

/-! ### 2. Classification of essential ideals, M-ideals, maximal ideals, and Jacobson radical -/

/-- **Characterization of Essential Ideals in `ZMod n`**: for `n = ∏ i : Fin k, p i ^ m i` with
`0 < k`, distinct primes `p i`, `0 < m i`, and `m' i ≤ m i`, the ideal `zmodPrimePowIdeal p m m'`
is essential if and only if `m' i < m i` for every `i`. -/
theorem isEssential_zmodPrimePowIdeal_iff {k : ℕ} {p m m' : Fin k → ℕ}
    (hk : 0 < k) (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) :
    IsEssential (zmodPrimePowIdeal p m m') ↔ ∀ i : Fin k, m' i < m i := by
  refine ⟨fun hess i ↦ ?_, fun hlt ↦ isEssential_iff.mpr ⟨?_, fun J hJ ↦ ?_⟩⟩
  · let c : Fin k → ℕ := fun j ↦ if j = i then m i - 1 else m j
    have hc_le : ∀ j, c j ≤ m j := fun j ↦ by
      dsimp only [c]; split_ifs with hj <;> [exact hj ▸ Nat.sub_le _ _; exact le_rfl]
    have hc_ne : zmodPrimePowIdeal p m c ≠ ⊥ := by
      rw [Ne, zmodPrimePowIdeal_eq_bot_iff hp hpair hc_le]
      intro hall; have hi := hall i; simp only [c, ↓reduceIte] at hi; have := hm i; omega
    have hinf := hess.inf_ne_bot hc_ne
    rw [zmodPrimePowIdeal_inf hp hpair hm' hc_le, Ne,
      zmodPrimePowIdeal_eq_bot_iff hp hpair (fun j ↦ max_le (hm' j) (hc_le j))] at hinf
    push Not at hinf; obtain ⟨j, hj⟩ := hinf
    by_cases hji : j = i
    · subst hji; simp only [c, ↓reduceIte] at hj; have := hm' j; omega
    · simp only [c, hji, ↓reduceIte, max_eq_right (hm' j), ne_eq, not_true_eq_false] at hj
  · rw [Ne, zmodPrimePowIdeal_eq_bot_iff hp hpair hm']
    exact fun hall ↦ (hlt ⟨0, hk⟩).ne (hall ⟨0, hk⟩)
  · obtain ⟨c, hc_le, rfl⟩ := exists_zmodPrimePowIdeal_eq hp J
    rw [Ne, zmodPrimePowIdeal_eq_bot_iff hp hpair hc_le] at hJ
    push Not at hJ; obtain ⟨j, hj_ne⟩ := hJ
    rw [zmodPrimePowIdeal_inf hp hpair hm' hc_le, Ne,
      zmodPrimePowIdeal_eq_bot_iff hp hpair (fun t ↦ max_le (hm' t) (hc_le t))]
    exact fun hall ↦ (max_lt (hlt j) (lt_of_le_of_ne (hc_le j) hj_ne)).ne (hall j)

/-- **Characterization of Ring `M`-Ideals in `ZMod n`**: for `n = ∏ i : Fin k, p i ^ m i` with
distinct primes `p i`, `0 < m i`, and `m' i ≤ m i`, the ideal `zmodPrimePowIdeal p m m'` is an
`M`-ideal of `ZMod n` if and only if there do not exist indices `i, j, s : Fin k` with `i ≠ j`,
`m' i < m i`, `m' j < m j`, and `m' s = m s`. -/
theorem isMIdeal_zmodPrimePowIdeal_iff {k : ℕ} {p m m' : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) :
    IsMIdeal (zmodPrimePowIdeal p m m') ↔
      ¬ ∃ i j s : Fin k, i ≠ j ∧ m' i < m i ∧ m' j < m j ∧ m' s = m s := by
  refine ⟨fun hM ⟨i, j, s, hij, hmi, hmj, hms⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have hsi : s ≠ i := fun hEq ↦ hmi.ne (hEq ▸ hms)
    have hsj : s ≠ j := fun hEq ↦ hmj.ne (hEq ▸ hms)
    let a : Fin k → ℕ := fun t ↦ if t = j then m' j else if t = s then 0 else m t
    let b : Fin k → ℕ := fun t ↦ if t = i then m' i else if t = s then 0 else m t
    have ha_le : ∀ t, a t ≤ m t := fun t ↦ by
      dsimp only [a]; split_ifs with htj <;> [exact htj ▸ hm' t; exact Nat.zero_le _; exact le_rfl]
    have hb_le : ∀ t, b t ≤ m t := fun t ↦ by
      dsimp only [b]; split_ifs with hti <;> [exact hti ▸ hm' t; exact Nat.zero_le _; exact le_rfl]
    have hJL : zmodPrimePowIdeal p m a ⊓ zmodPrimePowIdeal p m b ≠ ⊥ := by
      rw [zmodPrimePowIdeal_inf hp hpair ha_le hb_le, Ne,
        zmodPrimePowIdeal_eq_bot_iff hp hpair (fun t ↦ max_le (ha_le t) (hb_le t))]
      intro hall; have hs := hall s
      simp only [a, b, hsj, hsi, ↓reduceIte, max_self] at hs; exact (hm s).ne' hs.symm
    have hIJ : zmodPrimePowIdeal p m m' ⊓ zmodPrimePowIdeal p m a ≠ ⊥ := by
      rw [zmodPrimePowIdeal_inf hp hpair hm' ha_le, Ne,
        zmodPrimePowIdeal_eq_bot_iff hp hpair (fun t ↦ max_le (hm' t) (ha_le t))]
      intro hall; have hj := hall j; simp only [a, ↓reduceIte, max_self] at hj; exact hmj.ne hj
    have hIL : zmodPrimePowIdeal p m m' ⊓ zmodPrimePowIdeal p m b ≠ ⊥ := by
      rw [zmodPrimePowIdeal_inf hp hpair hm' hb_le, Ne,
        zmodPrimePowIdeal_eq_bot_iff hp hpair (fun t ↦ max_le (hm' t) (hb_le t))]
      intro hall; have hi := hall i; simp only [b, ↓reduceIte, max_self] at hi; exact hmi.ne hi
    have hbot : zmodPrimePowIdeal p m m' ⊓
        (zmodPrimePowIdeal p m a ⊓ zmodPrimePowIdeal p m b) = ⊥ := by
      rw [zmodPrimePowIdeal_inf hp hpair ha_le hb_le,
        zmodPrimePowIdeal_inf hp hpair hm' (fun t ↦ max_le (ha_le t) (hb_le t)),
        zmodPrimePowIdeal_eq_bot_iff hp hpair
          (fun t ↦ max_le (hm' t) (max_le (ha_le t) (hb_le t)))]
      intro t
      by_cases hti : t = i
      · subst hti; rw [show a t = m t by simp [a, hij, hsi.symm]]
        exact le_antisymm (max_le (hm' t) (max_le le_rfl (hb_le t)))
          ((le_max_left _ _).trans (le_max_right _ _))
      · by_cases htj : t = j
        · subst htj; rw [show b t = m t by simp [b, hij.symm, hsj.symm]]
          exact le_antisymm (max_le (hm' t) (max_le (ha_le t) le_rfl))
            ((le_max_right _ _).trans (le_max_right _ _))
        · by_cases hts : t = s
          · subst hts; rw [hms]
            exact le_antisymm (max_le le_rfl (max_le (ha_le t) (hb_le t))) (le_max_left _ _)
          · simp [a, b, hti, htj, hts, max_eq_right (hm' t)]
    exact hM.inf_ne_bot hJL hIJ hIL hbot
  · by_cases hall_lt : ∀ s : Fin k, m' s < m s
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [(zmodPrimePowIdeal_eq_bot_iff hp hpair hm').mpr fun i ↦ Fin.elim0 i]
        exact isMIdeal_bot
      · exact ((isEssential_zmodPrimePowIdeal_iff hk hp hpair hm hm').mpr hall_lt).isMIdeal
    · push Not at hall_lt; obtain ⟨s, hs_ge⟩ := hall_lt
      have hms : m' s = m s := le_antisymm (hm' s) hs_ge
      by_cases hall_eq : ∀ i : Fin k, m' i = m i
      · rw [(zmodPrimePowIdeal_eq_bot_iff hp hpair hm').mpr hall_eq]; exact isMIdeal_bot
      · push Not at hall_eq; obtain ⟨i, hi_ne⟩ := hall_eq
        have hmi : m' i < m i := lt_of_le_of_ne (hm' i) hi_ne
        have hother : ∀ j : Fin k, j ≠ i → m' j = m j := fun j hji ↦
          by_contra fun hj_ne ↦ hno ⟨i, j, s, hji.symm, hmi, lt_of_le_of_ne (hm' j) hj_ne, hms⟩
        rw [isMIdeal_iff_two']
        intro J L _ hIJ hIL
        obtain ⟨a, ha_le, rfl⟩ := exists_zmodPrimePowIdeal_eq hp J
        obtain ⟨b, hb_le, rfl⟩ := exists_zmodPrimePowIdeal_eq hp L
        have hlt_of_inf : ∀ {c : Fin k → ℕ}, (∀ t, c t ≤ m t) →
            zmodPrimePowIdeal p m m' ⊓ zmodPrimePowIdeal p m c ≠ ⊥ → c i < m i := fun hc hne ↦ by
          by_contra hge; apply hne
          rw [zmodPrimePowIdeal_inf hp hpair hm' hc,
            zmodPrimePowIdeal_eq_bot_iff hp hpair (fun t ↦ max_le (hm' t) (hc t))]
          intro t; by_cases hti : t = i
          · subst hti; rw [le_antisymm (hc t) (le_of_not_gt hge), max_eq_right (hm' t)]
          · rw [hother t hti, max_eq_left (hc t)]
        rw [zmodPrimePowIdeal_inf hp hpair ha_le hb_le,
          zmodPrimePowIdeal_inf hp hpair hm' (fun t ↦ max_le (ha_le t) (hb_le t)), Ne,
          zmodPrimePowIdeal_eq_bot_iff hp hpair
            (fun t ↦ max_le (hm' t) (max_le (ha_le t) (hb_le t)))]
        exact fun hall ↦
          (max_lt hmi (max_lt (hlt_of_inf ha_le hIJ) (hlt_of_inf hb_le hIL))).ne (hall i)

/-- Maximal two-sided ideals in `ZMod (∏ i, p i ^ m i)` correspond to single prime factors `p i`
(`m' i = 1` and `m' j = 0` for `j ≠ i`). -/
theorem isMaximal_zmodPrimePowIdeal_iff {k : ℕ} {p m m' : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) :
    (zmodPrimePowIdeal p m m').IsMaximal ↔
      ∃ i : Fin k, m' i = 1 ∧ ∀ j : Fin k, j ≠ i → m' j = 0 := by
  rw [isMaximal_iff]
  refine ⟨fun ⟨hne_top, hmax⟩ ↦ ?_, fun ⟨i, hmi1, hmj0⟩ ↦ ⟨?_, fun J hlt ↦ ?_⟩⟩
  · rw [Ne, zmodPrimePowIdeal_eq_top_iff hp hpair hm'] at hne_top
    push Not at hne_top; obtain ⟨i, hi_ne⟩ := hne_top
    have hi_pos : 1 ≤ m' i := Nat.one_le_iff_ne_zero.mpr hi_ne
    let c : Fin k → ℕ := fun j ↦ if j = i then 1 else 0
    have hc_le_m : ∀ j, c j ≤ m j := fun j ↦ by
      dsimp only [c]; split_ifs with hj <;> [exact hj ▸ hm j; exact Nat.zero_le _]
    have hc_ne_top : zmodPrimePowIdeal p m c ≠ ⊤ := by
      rw [Ne, zmodPrimePowIdeal_eq_top_iff hp hpair hc_le_m]
      intro hall; have h1 := hall i; simp [c] at h1
    have hle_ideal : zmodPrimePowIdeal p m m' ≤ zmodPrimePowIdeal p m c :=
      (zmodPrimePowIdeal_le_iff hp hpair hc_le_m).mpr fun j ↦ by
        dsimp only [c]; split_ifs with hj <;> [exact hj ▸ hi_pos; exact Nat.zero_le _]
    have hEq := eq_iff_le_not_lt.mpr ⟨hle_ideal, fun hlt ↦ hc_ne_top (hmax _ hlt)⟩
    have hm'_le_c := (zmodPrimePowIdeal_le_iff hp hpair hm').mp hEq.symm.le
    exact ⟨i, le_antisymm (by simpa [c] using hm'_le_c i) hi_pos,
      fun j hj ↦ Nat.eq_zero_of_le_zero (by simpa [c, hj] using hm'_le_c j)⟩
  · rw [Ne, zmodPrimePowIdeal_eq_top_iff hp hpair hm']; intro hall; have := hall i; omega
  · obtain ⟨c, hc_le, rfl⟩ := exists_zmodPrimePowIdeal_eq hp J
    have hc_le_m' := (zmodPrimePowIdeal_le_iff hp hpair hc_le).mp hlt.le
    rw [zmodPrimePowIdeal_eq_top_iff hp hpair hc_le]
    intro j; by_cases hji : j = i
    · subst hji
      refine (Nat.le_one_iff_eq_zero_or_eq_one.mp (hmi1 ▸ hc_le_m' j)).resolve_right fun h1 ↦
        hlt.not_ge ((zmodPrimePowIdeal_le_iff hp hpair hm').mpr fun t ↦ ?_)
      rcases eq_or_ne t j with rfl | hti
      · rw [hmi1, h1]
      · exact hmj0 t hti ▸ Nat.zero_le _
    · exact Nat.eq_zero_of_le_zero (hmj0 j hji ▸ hc_le_m' j)

private theorem geom_sum_one_sub {R : Type*} [CommRing R] (u : R) :
    ∀ K : ℕ, (∑ t ∈ Finset.range K, u ^ t) * (1 - u) = 1 - u ^ K
  | 0 => by simp
  | K + 1 => by rw [Finset.sum_range_succ, add_mul, geom_sum_one_sub u K, pow_succ]; ring

/-- The Jacobson radical `(⊥).jacobson` of `ZMod (∏ i, p i ^ m i)` (`0 < m i`) is generated by the
radical `∏ i, p i`. -/
theorem jacobson_bot_zmod_prime_pow {k : ℕ} {p m : Fin k → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j)) (hm : ∀ i, 0 < m i) :
    (⊥ : TwoSidedIdeal (ZMod (∏ i : Fin k, p i ^ m i))).jacobson =
      zmodPrimePowIdeal p m (fun _ ↦ 1) := by
  have hjac_le_max : ∀ {M : TwoSidedIdeal (ZMod (∏ i, p i ^ m i))}, M.IsMaximal →
      (⊥ : TwoSidedIdeal (ZMod (∏ i, p i ^ m i))).jacobson ≤ M := fun {M} hM x hx ↦ by
    by_contra hxM
    have htop := hM.isCoatom.2 _ (lt_of_le_not_ge le_sup_left
      (fun hle ↦ hxM (hle (mem_sup_right (subset_span (Set.mem_singleton x))))))
    obtain ⟨w, hwM, y, hyx, hsum⟩ := mem_sup.mp ((one_mem_iff _).mpr htop)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp
      (by rw [← asIdeal_span_singleton x]; exact mem_asIdeal.mpr hyx)
    obtain ⟨z, hz⟩ := (mem_jacobson_iff.mp hx) (-r)
    have hzw : z * w = 1 := sub_eq_zero.mp
      ((by rw [eq_sub_of_add_eq hsum]; ring : z * w - 1 = z * (-r) * x + z - 1).trans
        ((mem_bot _).mp hz))
    exact hM.ne_top ((one_mem_iff _).mp (hzw ▸ M.mul_mem_left z w hwM))
  refine le_antisymm ?_ ?_
  · obtain ⟨c, _, hEq⟩ := exists_zmodPrimePowIdeal_eq hp
      (⊥ : TwoSidedIdeal (ZMod (∏ i : Fin k, p i ^ m i))).jacobson
    rw [hEq, zmodPrimePowIdeal_le_iff hp hpair hm]; intro i
    have hMi_le : ∀ j, (if j = i then 1 else 0) ≤ m j := fun j ↦ by
      split_ifs with hj <;> [exact hj ▸ hm j; exact Nat.zero_le _]
    have hMi_max := (isMaximal_zmodPrimePowIdeal_iff hp hpair hm hMi_le).mpr
      ⟨i, by simp, fun j hj ↦ by simp [hj]⟩
    simpa using (zmodPrimePowIdeal_le_iff hp hpair hMi_le).mp (hEq ▸ hjac_le_max hMi_max) i
  · rw [zmodPrimePowIdeal_def, span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_jacobson_iff]; intro y
    let K : ℕ := ∑ i : Fin k, m i
    let g : ZMod (∏ i, p i ^ m i) := ((∏ i : Fin k, p i ^ 1 : ℕ) : ZMod (∏ i, p i ^ m i))
    have hgK : g ^ K = 0 := by
      have hdvd : (∏ i : Fin k, p i ^ m i) ∣ (∏ i : Fin k, p i ^ 1) ^ K := by
        rw [← Finset.prod_pow]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
        rw [pow_one]
        exact Nat.pow_dvd_pow (p i)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      obtain ⟨q, hq⟩ := hdvd
      rw [show g ^ K = ((∏ i, p i ^ m i : ℕ) : ZMod _) * (q : ZMod _) by
        simp only [g, ← Nat.cast_pow, hq, Nat.cast_mul], ZMod.natCast_self, zero_mul]
    let S : ZMod (∏ i, p i ^ m i) := ∑ t ∈ Finset.range K, (-(y * g)) ^ t
    refine ⟨S, (mem_bot _).mpr ?_⟩
    have hgeom := geom_sum_one_sub (-(y * g)) K
    rw [show (-(y * g)) ^ K = 0 by rw [neg_pow, mul_pow, hgK, mul_zero, mul_zero],
      sub_zero] at hgeom
    rw [show S * y * g + S - 1 = S * (1 - -(y * g)) - 1 by ring, hgeom, sub_self]

end ZModLattice

/-! ### 3. Concrete separation witnesses and counterexamples in `ZMod n` -/

section ConcreteWitnesses

private theorem primes_two_three : ∀ i : Fin 2, Nat.Prime (![2, 3] i) :=
  Fin.forall_fin_two.mpr ⟨by decide, by decide⟩

private theorem pairwise_two_three : Pairwise (fun i j : Fin 2 ↦ ![2, 3] i ≠ ![2, 3] j) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private theorem primes_two_three_five : ∀ i : Fin 3, Nat.Prime (![2, 3, 5] i) := by
  intro i; fin_cases i <;> decide

private theorem pairwise_two_three_five :
    Pairwise (fun i j : Fin 3 ↦ ![2, 3, 5] i ≠ ![2, 3, 5] j) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private theorem zmod_span_isMIdeal_iff {k N : ℕ} {p m m' : Fin k → ℕ} {x : ZMod N}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) (hN : (∏ i : Fin k, p i ^ m i) = N)
    (hx : ((∏ i : Fin k, p i ^ m' i : ℕ) : ZMod N) = x) :
    IsMIdeal (span ({x} : Set (ZMod N))) ↔
      ¬ ∃ i j s : Fin k, i ≠ j ∧ m' i < m i ∧ m' j < m j ∧ m' s = m s := by
  subst hN; subst hx; exact isMIdeal_zmodPrimePowIdeal_iff hp hpair hm hm'

private theorem zmod_span_isEssential_iff {k N : ℕ} {p m m' : Fin k → ℕ} {x : ZMod N}
    (hk : 0 < k) (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) (hN : (∏ i : Fin k, p i ^ m i) = N)
    (hx : ((∏ i : Fin k, p i ^ m' i : ℕ) : ZMod N) = x) :
    IsEssential (span ({x} : Set (ZMod N))) ↔ ∀ i : Fin k, m' i < m i := by
  subst hN; subst hx; exact isEssential_zmodPrimePowIdeal_iff hk hp hpair hm hm'

private theorem zmod_span_isMaximal_iff {k N : ℕ} {p m m' : Fin k → ℕ} {x : ZMod N}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) (hN : (∏ i : Fin k, p i ^ m i) = N)
    (hx : ((∏ i : Fin k, p i ^ m' i : ℕ) : ZMod N) = x) :
    (span ({x} : Set (ZMod N))).IsMaximal ↔
      ∃ i : Fin k, m' i = 1 ∧ ∀ j : Fin k, j ≠ i → m' j = 0 := by
  subst hN; subst hx; exact isMaximal_zmodPrimePowIdeal_iff hp hpair hm hm'

private theorem zmod_span_le_iff {k N : ℕ} {p m ma mb : Fin k → ℕ} {x y : ZMod N}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hmb : ∀ i, mb i ≤ m i) (hN : (∏ i : Fin k, p i ^ m i) = N)
    (hx : ((∏ i : Fin k, p i ^ ma i : ℕ) : ZMod N) = x)
    (hy : ((∏ i : Fin k, p i ^ mb i : ℕ) : ZMod N) = y) :
    span ({x} : Set (ZMod N)) ≤ span ({y} : Set (ZMod N)) ↔ ∀ i : Fin k, mb i ≤ ma i := by
  subst hN; subst hx; subst hy; exact zmodPrimePowIdeal_le_iff hp hpair hmb

private theorem zmod_span_inf_eq {k N : ℕ} {p m ma mb : Fin k → ℕ} {x y z : ZMod N}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hma : ∀ i, ma i ≤ m i) (hmb : ∀ i, mb i ≤ m i) (hN : (∏ i : Fin k, p i ^ m i) = N)
    (hx : ((∏ i : Fin k, p i ^ ma i : ℕ) : ZMod N) = x)
    (hy : ((∏ i : Fin k, p i ^ mb i : ℕ) : ZMod N) = y)
    (hz : ((∏ i : Fin k, p i ^ max (ma i) (mb i) : ℕ) : ZMod N) = z) :
    span ({x} : Set (ZMod N)) ⊓ span ({y} : Set (ZMod N)) = span ({z} : Set (ZMod N)) := by
  subst hN; subst hx; subst hy; subst hz; exact zmodPrimePowIdeal_inf hp hpair hma hmb

private theorem zmod_span_sup_eq {k N : ℕ} {p m ma mb : Fin k → ℕ} {x y z : ZMod N}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hma : ∀ i, ma i ≤ m i) (hmb : ∀ i, mb i ≤ m i) (hN : (∏ i : Fin k, p i ^ m i) = N)
    (hx : ((∏ i : Fin k, p i ^ ma i : ℕ) : ZMod N) = x)
    (hy : ((∏ i : Fin k, p i ^ mb i : ℕ) : ZMod N) = y)
    (hz : ((∏ i : Fin k, p i ^ min (ma i) (mb i) : ℕ) : ZMod N) = z) :
    span ({x} : Set (ZMod N)) ⊔ span ({y} : Set (ZMod N)) = span ({z} : Set (ZMod N)) := by
  subst hN; subst hx; subst hy; subst hz; exact zmodPrimePowIdeal_sup hp hpair hma hmb

private theorem zmod_span_eq_bot {k N : ℕ} {p m ma : Fin k → ℕ} {x : ZMod N}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hma : ∀ i, ma i ≤ m i) (hN : (∏ i : Fin k, p i ^ m i) = N)
    (hx : ((∏ i : Fin k, p i ^ ma i : ℕ) : ZMod N) = x) :
    span ({x} : Set (ZMod N)) = ⊥ ↔ ∀ i : Fin k, ma i = m i := by
  subst hN; subst hx; exact zmodPrimePowIdeal_eq_bot_iff hp hpair hma

private theorem zmod_jacobson_eq {k N : ℕ} {p m : Fin k → ℕ} {x : ZMod N}
    (hp : ∀ i, Nat.Prime (p i)) (hpair : Pairwise (fun i j ↦ p i ≠ p j))
    (hm : ∀ i, 0 < m i) (hN : (∏ i : Fin k, p i ^ m i) = N)
    (hx : ((∏ i : Fin k, p i ^ (1 : ℕ) : ℕ) : ZMod N) = x) :
    (⊥ : TwoSidedIdeal (ZMod N)).jacobson = span ({x} : Set (ZMod N)) := by
  subst hN; subst hx; exact jacobson_bot_zmod_prime_pow hp hpair hm

private theorem span_zero_eq_bot {N : ℕ} : span ({(0 : ZMod N)} : Set (ZMod N)) = ⊥ :=
  eq_bot_iff.mpr (span_le.mpr (Set.singleton_subset_iff.mpr (⊥ : TwoSidedIdeal _).zero_mem))

/-- **Non-essential, non-minimal `M`-ideal in `ZMod 12`**: `J = (3)` in `ZMod 12` is an `M`-ideal,
satisfies `(3) ⊓ (4) = ⊥` (hence is not essential), and properly contains `(6) ≠ ⊥` (hence is not
minimal). -/
theorem zmod_twelve_span_three_isMIdeal_not_isEssential_not_isAtom :
    let J : TwoSidedIdeal (ZMod 12) := span {(3 : ZMod 12)}
    IsMIdeal J ∧ ¬ IsEssential J ∧ ¬ IsAtom J ∧ J ⊓ span {(4 : ZMod 12)} = ⊥ := by
  intro J
  have hinf4 : J ⊓ span {(4 : ZMod 12)} = ⊥ := by
    rw [zmod_span_inf_eq (p := ![2, 3]) (m := ![2, 1]) (ma := ![0, 1]) (mb := ![2, 0])
      (z := (0 : ZMod 12)) primes_two_three pairwise_two_three (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), span_zero_eq_bot]
  refine ⟨(zmod_span_isMIdeal_iff (p := ![2, 3]) (m := ![2, 1]) (m' := ![0, 1]) primes_two_three
      pairwise_two_three (by decide) (by decide) (by decide) (by decide)).mpr (by decide),
    (zmod_span_isEssential_iff (p := ![2, 3]) (m := ![2, 1]) (m' := ![0, 1]) (by decide)
      primes_two_three pairwise_two_three (by decide) (by decide) (by decide)
      (by decide)).not.mpr (by decide), fun hatom ↦ ?_, hinf4⟩
  let K : TwoSidedIdeal (ZMod 12) := span {(6 : ZMod 12)}
  have hK_ne : K ≠ ⊥ := (zmod_span_eq_bot (p := ![2, 3]) (m := ![2, 1]) (ma := ![1, 1])
    primes_two_three pairwise_two_three (by decide) (by decide) (by decide)).not.mpr (by decide)
  exact hK_ne (hatom.2 K (lt_of_le_not_ge
    ((zmod_span_le_iff (p := ![2, 3]) (m := ![2, 1]) (ma := ![1, 1]) (mb := ![0, 1])
      primes_two_three pairwise_two_three (by decide) (by decide) (by decide) (by decide)).mpr
      (by decide))
    ((zmod_span_le_iff (p := ![2, 3]) (m := ![2, 1]) (ma := ![0, 1]) (mb := ![1, 1])
      primes_two_three pairwise_two_three (by decide) (by decide) (by decide)
      (by decide)).not.mpr (by decide))))

/-- **Jacobson radical of `ZMod 24`**: `(⊥).jacobson = (6)` is an `M`-ideal of `ZMod 24` that is
not essential because `(6) ⊓ (8) = ⊥`. -/
theorem zmod_twentyFour_jacobson_isMIdeal_not_isEssential :
    let J : TwoSidedIdeal (ZMod 24) := span {(6 : ZMod 24)}
    (⊥ : TwoSidedIdeal (ZMod 24)).jacobson = J ∧
      IsMIdeal J ∧ ¬ IsEssential J ∧ J ⊓ span {(8 : ZMod 24)} = ⊥ := by
  intro J
  refine ⟨zmod_jacobson_eq (p := ![2, 3]) (m := ![3, 1]) primes_two_three pairwise_two_three
      (by decide) (by decide) (by decide),
    (zmod_span_isMIdeal_iff (p := ![2, 3]) (m := ![3, 1]) (m' := ![1, 1]) primes_two_three
      pairwise_two_three (by decide) (by decide) (by decide) (by decide)).mpr (by decide),
    (zmod_span_isEssential_iff (p := ![2, 3]) (m := ![3, 1]) (m' := ![1, 1]) (by decide)
      primes_two_three pairwise_two_three (by decide) (by decide) (by decide)
      (by decide)).not.mpr (by decide), ?_⟩
  rw [zmod_span_inf_eq (p := ![2, 3]) (m := ![3, 1]) (ma := ![1, 1]) (mb := ![3, 0])
    (z := (0 : ZMod 24)) primes_two_three pairwise_two_three (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), span_zero_eq_bot]

/-- **Non-`M`-ideal in `ZMod 30`**: `J = (2)` in `ZMod 30` is nonzero and is not an `M`-ideal,
with `(2) ⊓ (3) = (6)`, `(2) ⊓ (5) = (10)`, `(3) ⊓ (5) = (15)`, and `(2) ⊓ ((3) ⊓ (5)) = ⊥`. -/
theorem zmod_thirty_span_two_not_isMIdeal :
    let J : TwoSidedIdeal (ZMod 30) := span {(2 : ZMod 30)}
    let I₁ : TwoSidedIdeal (ZMod 30) := span {(3 : ZMod 30)}
    let I₂ : TwoSidedIdeal (ZMod 30) := span {(5 : ZMod 30)}
    J ≠ ⊥ ∧ ¬ IsMIdeal J ∧ J ⊓ I₁ = span {(6 : ZMod 30)} ∧ J ⊓ I₂ = span {(10 : ZMod 30)} ∧
      I₁ ⊓ I₂ = span {(15 : ZMod 30)} ∧ J ⊓ (I₁ ⊓ I₂) = ⊥ := by
  intro J I₁ I₂
  have h12 : I₁ ⊓ I₂ = span {(15 : ZMod 30)} :=
    zmod_span_inf_eq (p := ![2, 3, 5]) (m := ![1, 1, 1]) (ma := ![0, 1, 0]) (mb := ![0, 0, 1])
      primes_two_three_five pairwise_two_three_five (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨(zmod_span_eq_bot (p := ![2, 3, 5]) (m := ![1, 1, 1]) (ma := ![1, 0, 0])
      primes_two_three_five pairwise_two_three_five (by decide) (by decide)
      (by decide)).not.mpr (by decide),
    (zmod_span_isMIdeal_iff (p := ![2, 3, 5]) (m := ![1, 1, 1]) (m' := ![1, 0, 0])
      primes_two_three_five pairwise_two_three_five (by decide) (by decide) (by decide)
      (by decide)).not.mpr (by decide),
    zmod_span_inf_eq (p := ![2, 3, 5]) (m := ![1, 1, 1]) (ma := ![1, 0, 0]) (mb := ![0, 1, 0])
      primes_two_three_five pairwise_two_three_five (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    zmod_span_inf_eq (p := ![2, 3, 5]) (m := ![1, 1, 1]) (ma := ![1, 0, 0]) (mb := ![0, 0, 1])
      primes_two_three_five pairwise_two_three_five (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h12, ?_⟩
  rw [h12, zmod_span_inf_eq (p := ![2, 3, 5]) (m := ![1, 1, 1]) (ma := ![1, 0, 0])
    (mb := ![0, 1, 1]) (z := (0 : ZMod 30)) primes_two_three_five pairwise_two_three_five
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), span_zero_eq_bot]

/-- **Product of `M`-ideals need not be an `M`-ideal (`ZMod 900`)**: in `ZMod 900`, `(6)` and
`(10)` are `M`-ideals, whereas `(6) * (10) = (60)` is not an `M`-ideal. -/
theorem zmod_nineHundred_mul_isMIdeal_not_isMIdeal :
    let I₁ : TwoSidedIdeal (ZMod 900) := span {(6 : ZMod 900)}
    let I₂ : TwoSidedIdeal (ZMod 900) := span {(10 : ZMod 900)}
    IsMIdeal I₁ ∧ IsMIdeal I₂ ∧ I₁ * I₂ = span {(60 : ZMod 900)} ∧ ¬ IsMIdeal (I₁ * I₂) := by
  intro I₁ I₂
  have hmul : I₁ * I₂ = span {(60 : ZMod 900)} := by
    dsimp only [I₁, I₂]; rw [span_singleton_mul_commRing, show (6 : ZMod 900) * 10 = 60 by norm_num]
  refine ⟨(zmod_span_isMIdeal_iff (p := ![2, 3, 5]) (m := ![2, 2, 2]) (m' := ![1, 1, 0])
      primes_two_three_five pairwise_two_three_five (by decide) (by decide) (by decide)
      (by norm_num [Fin.prod_univ_three])).mpr (by decide),
    (zmod_span_isMIdeal_iff (p := ![2, 3, 5]) (m := ![2, 2, 2]) (m' := ![1, 0, 1])
      primes_two_three_five pairwise_two_three_five (by decide) (by decide) (by decide)
      (by norm_num [Fin.prod_univ_three])).mpr (by decide), hmul, ?_⟩
  rw [hmul]
  exact (zmod_span_isMIdeal_iff (p := ![2, 3, 5]) (m := ![2, 2, 2]) (m' := ![2, 1, 1])
    primes_two_three_five pairwise_two_three_five (by decide) (by decide) (by decide)
    (by norm_num [Fin.prod_univ_three])).not.mpr (by decide)

/-- **A maximal ideal need not be an `M`-ideal (`ZMod 180`)**: in `ZMod 180`, `M = (5)` is a
maximal two-sided ideal that is not an `M`-ideal. -/
theorem zmod_oneEighty_maximal_span_five_not_isMIdeal :
    let M : TwoSidedIdeal (ZMod 180) := span {(5 : ZMod 180)}
    M.IsMaximal ∧ ¬ IsMIdeal M := by
  intro M
  refine ⟨(zmod_span_isMaximal_iff (p := ![2, 3, 5]) (m := ![2, 2, 1]) (m' := ![0, 0, 1])
      primes_two_three_five pairwise_two_three_five (by decide) (by decide) (by decide)
      (by norm_num [Fin.prod_univ_three])).mpr ⟨2, rfl, fun j hj ↦ by fin_cases j <;> simp_all⟩,
    (zmod_span_isMIdeal_iff (p := ![2, 3, 5]) (m := ![2, 2, 1]) (m' := ![0, 0, 1])
      primes_two_three_five pairwise_two_three_five (by decide) (by decide) (by decide)
      (by norm_num [Fin.prod_univ_three])).not.mpr (by decide)⟩

/-- **The Jacobson radical need not be an `M`-ideal (`ZMod 180`)**: in `ZMod 180`,
`(⊥).jacobson = (30)` is not an `M`-ideal. -/
theorem zmod_oneEighty_jacobson_not_isMIdeal :
    (⊥ : TwoSidedIdeal (ZMod 180)).jacobson = span {(30 : ZMod 180)} ∧
      ¬ IsMIdeal (⊥ : TwoSidedIdeal (ZMod 180)).jacobson := by
  have hjac : (⊥ : TwoSidedIdeal (ZMod 180)).jacobson = span {(30 : ZMod 180)} :=
    zmod_jacobson_eq (p := ![2, 3, 5]) (m := ![2, 2, 1]) primes_two_three_five
      pairwise_two_three_five (by decide) (by decide) (by norm_num [Fin.prod_univ_three])
  exact ⟨hjac, hjac ▸ (zmod_span_isMIdeal_iff (p := ![2, 3, 5]) (m := ![2, 2, 1])
    (m' := ![1, 1, 1]) primes_two_three_five pairwise_two_three_five (by decide) (by decide)
    (by decide) (by norm_num [Fin.prod_univ_three])).not.mpr (by decide)⟩

/-- **Non-uniqueness of `M`-complements (`ZMod 12`)**: in `ZMod 12`, for `N = (4)`, `C₁ = (3)` and
`C₂ = (6)` are distinct `M`-complements of `N`. -/
theorem zmod_twelve_mComplement_not_unique :
    let N : TwoSidedIdeal (ZMod 12) := span {(4 : ZMod 12)}
    let C₁ : TwoSidedIdeal (ZMod 12) := span {(3 : ZMod 12)}
    let C₂ : TwoSidedIdeal (ZMod 12) := span {(6 : ZMod 12)}
    C₁ ≠ C₂ ∧ IsMComplement N C₁ ∧ IsMComplement N C₂ := by
  intro N C₁ C₂
  have hne : C₁ ≠ C₂ := fun hEq ↦
    ((zmod_span_le_iff (p := ![2, 3]) (m := ![2, 1]) (ma := ![0, 1]) (mb := ![1, 1])
      primes_two_three pairwise_two_three (by decide) (by decide) (by decide)
      (by decide)).not.mpr (by decide)) hEq.le
  have hinf1 : N ⊓ C₁ = ⊥ := by
    rw [zmod_span_inf_eq (p := ![2, 3]) (m := ![2, 1]) (ma := ![2, 0]) (mb := ![0, 1])
      (z := (0 : ZMod 12)) primes_two_three pairwise_two_three (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), span_zero_eq_bot]
  have hsup1 : N ⊔ C₁ = span {(1 : ZMod 12)} :=
    zmod_span_sup_eq (p := ![2, 3]) (m := ![2, 1]) (ma := ![2, 0]) (mb := ![0, 1])
      primes_two_three pairwise_two_three (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hM1 : IsMIdeal (N ⊔ C₁) := by
    rw [hsup1, (one_mem_iff (span ({(1 : ZMod 12)} : Set (ZMod 12)))).mp
      (subset_span (Set.mem_singleton (1 : ZMod 12)))]
    exact isMIdeal_top
  have hinf2 : N ⊓ C₂ = ⊥ := by
    rw [zmod_span_inf_eq (p := ![2, 3]) (m := ![2, 1]) (ma := ![2, 0]) (mb := ![1, 1])
      (z := (0 : ZMod 12)) primes_two_three pairwise_two_three (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), span_zero_eq_bot]
  have hsup2 : N ⊔ C₂ = span {(2 : ZMod 12)} :=
    zmod_span_sup_eq (p := ![2, 3]) (m := ![2, 1]) (ma := ![2, 0]) (mb := ![1, 1])
      primes_two_three pairwise_two_three (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hM2 : IsMIdeal (N ⊔ C₂) := hsup2 ▸
    (zmod_span_isMIdeal_iff (p := ![2, 3]) (m := ![2, 1]) (m' := ![1, 0]) primes_two_three
      pairwise_two_three (by decide) (by decide) (by decide) (by decide)).mpr (by decide)
  exact ⟨hne, isMComplement_iff.mpr ⟨hinf1, hM1⟩, isMComplement_iff.mpr ⟨hinf2, hM2⟩⟩

end ConcreteWitnesses

end Papers.arxiv_2504_14829
