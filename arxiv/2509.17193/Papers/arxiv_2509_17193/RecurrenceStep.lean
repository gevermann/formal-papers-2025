module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. David Christopher and M. Davamani Christober, "On asymptotic formula of the partition function
p_A(n)", arXiv:2509.17193 (v1; originally INTEGERS, Vol. 14 (2014) #A2),
https://arxiv.org/abs/2509.17193. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_17193.Basic

import Papers.arxiv_2509_17193.Errata

/-!
# Difference Recurrences and Linear Congruences for Restricted Partitions

Finite-difference recurrences, linear congruence counting lemmas, and GCD-scaled inductive
difference equations for the restricted partition function $p_A(n)$:

- **Base case (`k = 2`)**: `Papers.«arxiv-2509.17193».partCount_pair_diff_eq_sum`,
  `partCount_pair_succ_mul_add`, `sum_partCount_singleton_eq_one`, `partCount_pair_mul_add`.
- **Linear congruences**: `Papers.«arxiv-2509.17193».exists_mul_modEq_iff_gcd_dvd`,
  `card_filter_mul_modEq_eq_gcd`, `card_filter_mul_modEq_eq_one`.
- **Inductive difference equations & Euclidean scaling**: `existsUnique_ediv_emod_decomp`,
  `prod_erase_eq_pow_mul_prod_image`, `ediv_emod_scaled_spec`, `partCount_diff_eq_sum_dvd`,
  `partCount_succ_mul_add_eq_sum_dvd`, `partCount_diff_eq_sum_scaled`,
  `partCount_succ_mul_add_eq_sum_scaled`.

## Source correspondence (`p_A_n_.tex`, Section 2.2)

- `\label{eqn5}`: `partCount_pair_diff_eq_sum`, `partCount_pair_succ_mul_add`,
  `sum_partCount_singleton_eq_one`, `partCount_pair_mul_add`.
- `\label{eqn3}`: `exists_mul_modEq_iff_gcd_dvd`, `card_filter_mul_modEq_eq_gcd`,
  `card_filter_mul_modEq_eq_one`.
- `\label{eqn4}`: `existsUnique_ediv_emod_decomp`, `prod_erase_eq_pow_mul_prod_image`,
  `ediv_emod_scaled_spec`, `partCount_diff_eq_sum_dvd`, `partCount_succ_mul_add_eq_sum_dvd`,
  `partCount_diff_eq_sum_scaled`, `partCount_succ_mul_add_eq_sum_scaled`.
-/

public section

namespace Papers.arxiv_2509_17193

open scoped Finset BigOperators

/-! ### Base case `k = 2` -/

/-- Difference recurrence for two distinct parts `a₁ ≠ a₂` with `0 < a₂` and `1 ≤ l`:
$p_{\{a_1, a_2\}}(a_1 a_2 l + r) - p_{\{a_1, a_2\}}(a_1 a_2 (l - 1) + r) =
\sum_{i = 0}^{a_1 - 1} p_{\{a_1\}}(a_1 a_2 l + r - i a_2)$. -/
theorem partCount_pair_diff_eq_sum {a₁ a₂ : ℕ} (ha₂ : 0 < a₂) (hne : a₁ ≠ a₂)
    {l : ℕ} (hl : 1 ≤ l) (r : ℕ) :
    partCount ({a₁, a₂} : Set ℕ) (a₁ * a₂ * l + r) -
        partCount ({a₁, a₂} : Set ℕ) (a₁ * a₂ * (l - 1) + r) =
      ∑ i ∈ Finset.range a₁, partCount {a₁} (a₁ * a₂ * l + r - i * a₂) := by
  have ha₂_mem : a₂ ∈ ({a₁, a₂} : Set ℕ) := by simp
  have hle : a₁ * a₂ ≤ a₁ * a₂ * l + r := by
    calc a₁ * a₂ = a₁ * a₂ * 1 := (mul_one _).symm
      _ ≤ a₁ * a₂ * l := Nat.mul_le_mul_left _ hl
      _ ≤ a₁ * a₂ * l + r := Nat.le_add_right _ r
  have hrec := partCount_sub_mul_eq_sum ha₂_mem ha₂ a₁ (a₁ * a₂ * l + r) hle
  have hsdiff : ({a₁, a₂} : Set ℕ) \ {a₂} = {a₁} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · exact (hx rfl).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hne⟩
  have hsub : a₁ * a₂ * l + r - a₁ * a₂ = a₁ * a₂ * (l - 1) + r := by
    rcases l with _ | l
    · omega
    · simp only [Nat.add_sub_cancel]
      rw [Nat.mul_add, mul_one]
      omega
  rw [hsdiff, hsub] at hrec
  omega

/-- Subtraction-free additive form of the two-part difference recurrence for distinct parts
`a₁ ≠ a₂` with `0 < a₂` at step `l + 1`:
$p_{\{a_1, a_2\}}(a_1 a_2 (l + 1) + r) = p_{\{a_1, a_2\}}(a_1 a_2 l + r) +
\sum_{i = 0}^{a_1 - 1} p_{\{a_1\}}(a_1 a_2 (l + 1) + r - i a_2)$. -/
theorem partCount_pair_succ_mul_add {a₁ a₂ : ℕ} (ha₂ : 0 < a₂) (hne : a₁ ≠ a₂) (l r : ℕ) :
    partCount ({a₁, a₂} : Set ℕ) (a₁ * a₂ * (l + 1) + r) =
      partCount ({a₁, a₂} : Set ℕ) (a₁ * a₂ * l + r) +
        ∑ i ∈ Finset.range a₁, partCount {a₁} (a₁ * a₂ * (l + 1) + r - i * a₂) := by
  have hdiff := partCount_pair_diff_eq_sum ha₂ hne (show 1 ≤ l + 1 from Nat.succ_pos l) r
  have hle : partCount ({a₁, a₂} : Set ℕ) (a₁ * a₂ * l + r) ≤
      partCount ({a₁, a₂} : Set ℕ) (a₁ * a₂ * (l + 1) + r) := by
    have ha₂_mem : a₂ ∈ ({a₁, a₂} : Set ℕ) := by simp
    have hmn : a₁ * a₂ ≤ a₁ * a₂ * (l + 1) + r := by
      rw [Nat.mul_add, mul_one]
      omega
    have hrec := partCount_sub_mul_eq_sum ha₂_mem ha₂ a₁ (a₁ * a₂ * (l + 1) + r) hmn
    have hsub : a₁ * a₂ * (l + 1) + r - a₁ * a₂ = a₁ * a₂ * l + r := by
      rw [Nat.mul_add, mul_one]
      omega
    rw [hsub] at hrec
    omega
  rw [Nat.add_sub_cancel] at hdiff
  omega

/-- For coprime `a₁` and `a₂` with `0 < a₁`, exactly one term in
$\sum_{i = 0}^{a_1 - 1} p_{\{a_1\}}(a_1 a_2 (l + 1) + r - i a_2)$ is nonzero, so the sum is `1`. -/
theorem sum_partCount_singleton_eq_one {a₁ a₂ : ℕ} (ha₁ : 0 < a₁)
    (hcop : Nat.Coprime a₁ a₂) (l r : ℕ) :
    ∑ i ∈ Finset.range a₁, partCount {a₁} (a₁ * a₂ * (l + 1) + r - i * a₂) = 1 := by
  have hterm : ∀ i ∈ Finset.range a₁,
      partCount {a₁} (a₁ * a₂ * (l + 1) + r - i * a₂) =
        if (a₁ : ℤ) ∣ ((r : ℤ) - (i : ℤ) * (a₂ : ℤ)) then 1 else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [partCount_singleton ha₁]
    have hle : i * a₂ ≤ a₁ * a₂ * (l + 1) + r := by
      calc i * a₂ ≤ a₁ * a₂ := Nat.mul_le_mul_right a₂ hi.le
        _ ≤ a₁ * a₂ * (l + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos l)
        _ ≤ a₁ * a₂ * (l + 1) + r := Nat.le_add_right _ r
    have hdvd : a₁ ∣ (a₁ * a₂ * (l + 1) + r - i * a₂) ↔
        (a₁ : ℤ) ∣ ((r : ℤ) - (i : ℤ) * (a₂ : ℤ)) := by
      rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hle]
      push_cast
      have hmul : ((a₁ : ℤ) * (a₂ : ℤ) * ((l : ℤ) + 1) + (r : ℤ) - (i : ℤ) * (a₂ : ℤ)) =
          (a₁ : ℤ) * ((a₂ : ℤ) * ((l : ℤ) + 1)) + ((r : ℤ) - (i : ℤ) * (a₂ : ℤ)) := by ring
      rw [hmul, Int.dvd_add_right (dvd_mul_right _ _)]
    simp only [hdvd]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_boole, Nat.cast_id]
  rw [Finset.card_filter]
  have hfilter : #{i ∈ Finset.range a₁ | (a₁ : ℤ) ∣ ((r : ℤ) - (i : ℕ) * (a₂ : ℤ))} =
      a₁ / a₁ :=
    card_filter_dvd_sub_mul ha₁ (dvd_refl a₁) hcop.symm
  rw [← Finset.card_filter, hfilter, Nat.div_self ha₁]

/-- Exact closed form for the two-part restricted partition count: for distinct coprime positive
integers `a₁ ≠ a₂` and all `l r : ℕ`,
$p_{\{a_1, a_2\}}(a_1 a_2 l + r) = l + p_{\{a_1, a_2\}}(r)$. -/
theorem partCount_pair_mul_add {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hne : a₁ ≠ a₂) (hcop : Nat.Coprime a₁ a₂) (l r : ℕ) :
    partCount ({a₁, a₂} : Set ℕ) (a₁ * a₂ * l + r) =
      l + partCount ({a₁, a₂} : Set ℕ) r := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [partCount_pair_succ_mul_add ha₂ hne l r, sum_partCount_singleton_eq_one ha₁ hcop l r, ih]
    omega

/-! ### Linear congruence lemma -/

/-- Linear congruence solvability: `∃ x : ℕ, ak * x ≡ r [MOD s]` holds if and only if
`Nat.gcd ak s ∣ r`. -/
theorem exists_mul_modEq_iff_gcd_dvd (ak s r : ℕ) :
    (∃ x : ℕ, ak * x ≡ r [MOD s]) ↔ Nat.gcd ak s ∣ r := by
  constructor
  · rintro ⟨x, hx⟩
    have hzdvd : ((Nat.gcd ak s : ℕ) : ℤ) ∣ (r : ℤ) - (ak : ℤ) * (x : ℤ) := by
      have hs : (s : ℤ) ∣ (r : ℤ) - (ak : ℤ) * (x : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        exact Int.natCast_modEq_iff.mpr hx
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ak s)) hs
    have hgcd_ak : ((Nat.gcd ak s : ℕ) : ℤ) ∣ (ak : ℤ) * (x : ℤ) :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ak s)) (x : ℤ)
    have hr : ((Nat.gcd ak s : ℕ) : ℤ) ∣ (r : ℤ) := by
      have h := dvd_add hzdvd hgcd_ak
      simpa using h
    exact Int.natCast_dvd_natCast.mp hr
  · rintro ⟨q, rfl⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · refine ⟨q, ?_⟩
      simp [Nat.gcd_zero_right, Nat.ModEq]
    · have hbez := Nat.gcd_eq_gcd_ab ak s
      set z : ℤ := Nat.gcdA ak s * (q : ℤ)
      set x : ℕ := (z % (s : ℤ)).toNat
      have hs0 : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hs.ne'
      have hxmod : (x : ℤ) ≡ z [ZMOD (s : ℤ)] := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg z hs0), Int.modEq_iff_dvd]
        refine ⟨z / (s : ℤ), ?_⟩
        linarith [Int.mul_ediv_add_emod z (s : ℤ)]
      refine ⟨x, Int.natCast_modEq_iff.mp ?_⟩
      have hmul : (ak : ℤ) * (x : ℤ) ≡ (ak : ℤ) * z [ZMOD (s : ℤ)] :=
        Int.ModEq.mul_left (ak : ℤ) hxmod
      have hcong : (ak : ℤ) * z ≡ ((Nat.gcd ak s * q : ℕ) : ℤ) [ZMOD (s : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨Nat.gcdB ak s * (q : ℤ), ?_⟩
        push_cast
        have h' : (ak : ℤ) * Nat.gcdA ak s = (Nat.gcd ak s : ℤ) - (s : ℤ) * Nat.gcdB ak s := by
          linarith
        calc (Nat.gcd ak s : ℤ) * (q : ℤ) - (ak : ℤ) * (Nat.gcdA ak s * (q : ℤ))
            = ((Nat.gcd ak s : ℤ) - (ak : ℤ) * Nat.gcdA ak s) * (q : ℤ) := by ring
          _ = (s : ℤ) * (Nat.gcdB ak s * (q : ℤ)) := by rw [h']; ring
      exact hmul.trans hcong

/-- When `0 < s` and `Nat.gcd ak s ∣ r`, the congruence `ak * x ≡ r [MOD s]` has exactly
`Nat.gcd ak s` solutions `x ∈ Finset.range s`. -/
theorem card_filter_mul_modEq_eq_gcd {ak s r : ℕ} (hs : 0 < s) (hdvd : Nat.gcd ak s ∣ r) :
    #{x ∈ Finset.range s | ak * x ≡ r [MOD s]} = Nat.gcd ak s := by
  set g := Nat.gcd ak s
  have hg : 0 < g := Nat.gcd_pos_of_pos_right ak hs
  set ak' := ak / g
  set s' := s / g
  set r' := r / g
  have hak_eq : g * ak' = ak := Nat.mul_div_cancel' (Nat.gcd_dvd_left ak s)
  have hs_eq : g * s' = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right ak s)
  have hr_eq : g * r' = r := Nat.mul_div_cancel' hdvd
  have hs' : 0 < s' := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right ak s)) hg
  have hcop : Nat.Coprime ak' s' := Nat.coprime_div_gcd_div_gcd hg
  have hs's : s' ∣ s := ⟨g, by rw [← hs_eq, mul_comm]⟩
  have hpred : ∀ x : ℕ, ak * x ≡ r [MOD s] ↔
      (s' : ℤ) ∣ ((r' : ℤ) - ((x : ℕ) : ℤ) * (ak' : ℤ)) := by
    intro x
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    push_cast
    have hs_cast : (s : ℤ) = (g : ℤ) * (s' : ℤ) := by exact_mod_cast hs_eq.symm
    have hak_cast : (ak : ℤ) = (g : ℤ) * (ak' : ℤ) := by exact_mod_cast hak_eq.symm
    have hr_cast : (r : ℤ) = (g : ℤ) * (r' : ℤ) := by exact_mod_cast hr_eq.symm
    have hg0 : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
    rw [hs_cast, hak_cast, hr_cast]
    have hmul : (g : ℤ) * (r' : ℤ) - (g : ℤ) * (ak' : ℤ) * (x : ℤ) =
        (g : ℤ) * ((r' : ℤ) - (x : ℤ) * (ak' : ℤ)) := by ring
    rw [hmul, Int.mul_dvd_mul_iff_left hg0]
  have hfilt : {x ∈ Finset.range s | ak * x ≡ r [MOD s]} =
      {x ∈ Finset.range s | (s' : ℤ) ∣ ((r' : ℤ) - ((x : ℕ) : ℤ) * (ak' : ℤ))} := by
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact hpred x
  rw [hfilt, card_filter_dvd_sub_mul hs' hs's hcop]
  exact Nat.div_eq_of_eq_mul_left hs' hs_eq.symm

/-- When `0 < s` and `Nat.Coprime ak s`, the congruence `ak * x ≡ r [MOD s]` has a unique
solution `x ∈ Finset.range s`. -/
theorem card_filter_mul_modEq_eq_one {ak s : ℕ} (hs : 0 < s) (hcop : Nat.Coprime ak s)
    {r : ℕ} :
    #{x ∈ Finset.range s | ak * x ≡ r [MOD s]} = 1 := by
  have hdvd : Nat.gcd ak s ∣ r := by
    rw [hcop]
    exact one_dvd r
  rw [card_filter_mul_modEq_eq_gcd hs hdvd, hcop]

/-! ### Inductive step difference equations -/

/-- Uniqueness and existence of the Euclidean decomposition `m = d * q + r` with `q : ℤ`, `r : ℕ`,
and `r < d` for `d > 0`. -/
theorem existsUnique_ediv_emod_decomp (m : ℤ) {d : ℕ} (hd : 0 < d) :
    ∃! p : ℤ × ℕ, p.2 < d ∧ m = (d : ℤ) * p.1 + (p.2 : ℤ) := by
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  refine ⟨⟨m / (d : ℤ), (m % (d : ℤ)).toNat⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hlt : m % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos m hdZ
      have hnonneg : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m hd0
      exact Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg hnonneg])
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg m hd0), Int.mul_ediv_add_emod]
  · rintro ⟨q, r⟩ ⟨hr_lt, hm⟩
    have hr_nonneg : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    have hr_ltZ : (r : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr hr_lt
    have hq : m / (d : ℤ) = q := by
      rw [hm, add_comm, mul_comm (d : ℤ) q, Int.add_mul_ediv_right _ _ hd0,
        Int.ediv_eq_zero_of_lt hr_nonneg hr_ltZ, zero_add]
    have hr : (m % (d : ℤ)).toNat = r := by
      have hmod : m % (d : ℤ) = (r : ℤ) := by
        rw [hm, add_comm, mul_comm (d : ℤ) q, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt hr_nonneg hr_ltZ]
      rw [hmod, Int.toNat_natCast]
    exact Prod.ext hq.symm hr.symm

/-- For a nonempty finite set `B` of positive integers with `s = B.gcd id`, we have `0 < s`,
`∏ b ∈ B, b = s ^ B.card * ∏ b' ∈ B.image (· / s), b'`, and `s ∣ ∏ b ∈ B, b`. -/
theorem prod_erase_eq_pow_mul_prod_image {B : Finset ℕ} (hB : B.Nonempty)
    (hposB : ∀ b ∈ B, 0 < b) :
    0 < B.gcd id ∧
      ∏ b ∈ B, b = (B.gcd id) ^ B.card * ∏ b' ∈ B.image (· / B.gcd id), b' ∧
      B.gcd id ∣ ∏ b ∈ B, b := by
  set s := B.gcd id
  obtain ⟨b₀, hb₀⟩ := hB
  have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hb₀) (hposB b₀ hb₀)
  have hinj : Set.InjOn (· / s) (B : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have h1 : s * (a / s) = a := Nat.mul_div_cancel' (Finset.gcd_dvd ha)
    have h2 : s * (b / s) = b := Nat.mul_div_cancel' (Finset.gcd_dvd hb)
    rw [← h1, ← h2, hab]
  have hprod_img : ∏ b' ∈ B.image (· / s), b' = ∏ b ∈ B, (b / s) := Finset.prod_image hinj
  have hprod_eq : ∏ b ∈ B, b = s ^ B.card * ∏ b' ∈ B.image (· / s), b' := by
    rw [hprod_img, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    change b = s * (b / s)
    exact (Nat.mul_div_cancel' (Finset.gcd_dvd (f := id) hb)).symm
  have hs_dvd : s ∣ ∏ b ∈ B, b :=
    dvd_trans (Finset.gcd_dvd hb₀) (Finset.dvd_prod_of_mem id hb₀)
  exact ⟨hs_pos, hprod_eq, hs_dvd⟩

private lemma partCount_diff_aux {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    {ak : ℕ} (hak : ak ∈ A) (hB : (A.erase ak).Nonempty) {l : ℕ} (hl : 1 ≤ l) (r : ℕ) :
    partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r) =
      partCount (A : Set ℕ) ((∏ a ∈ A, a) * (l - 1) + r) +
        ∑ i ∈ (Finset.range (∏ b ∈ A.erase ak, b)).filter
            (fun i ↦ (((A.erase ak).gcd id : ℕ) : ℤ) ∣
              ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ))),
          partCount ((A.erase ak : Finset ℕ) : Set ℕ) ((∏ a ∈ A, a) * l + r - i * ak) := by
  set B := A.erase ak
  set P := ∏ b ∈ B, b
  set s := B.gcd id
  have hak_pos : 0 < ak := hpos ak hak
  have hM : ak * P = ∏ a ∈ A, a := Finset.mul_prod_erase A id hak
  have hle_P : P * ak ≤ (∏ a ∈ A, a) * l + r := by
    calc P * ak = (∏ a ∈ A, a) * 1 := by rw [← hM, mul_comm, mul_one]
      _ ≤ (∏ a ∈ A, a) * l := Nat.mul_le_mul_left _ hl
      _ ≤ (∏ a ∈ A, a) * l + r := Nat.le_add_right _ r
  have hrec := partCount_sub_mul_eq_sum (Finset.mem_coe.mpr hak) hak_pos P
    ((∏ a ∈ A, a) * l + r) hle_P
  have hdiff_set : (A : Set ℕ) \ {ak} = (B : Set ℕ) := by
    ext x
    simp [B]
  have hsub_eq : (∏ a ∈ A, a) * l + r - P * ak = (∏ a ∈ A, a) * (l - 1) + r := by
    rcases l with _ | l
    · omega
    · simp only [Nat.add_sub_cancel]
      rw [Nat.mul_add, mul_one, ← hM, mul_comm ak P]
      omega
  rw [hdiff_set, hsub_eq] at hrec
  rw [hrec]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range P)
    (fun i ↦ (s : ℤ) ∣ ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)))]
  have hzero : ∑ i ∈ (Finset.range P).filter
      (fun i ↦ ¬ (s : ℤ) ∣ ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ))),
      partCount (B : Set ℕ) ((∏ a ∈ A, a) * l + r - i * ak) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hposB : ∀ b ∈ B, 0 < b := fun b hb ↦ hpos b (Finset.mem_of_mem_erase hb)
    have hdiv := partCount_eq_div_gcd hB hposB ((∏ a ∈ A, a) * l + r - i * ak)
    have hs_dvd_P : s ∣ P := (prod_erase_eq_pow_mul_prod_image hB hposB).2.2
    have hs_dvd_M : s ∣ ∏ a ∈ A, a := by
      rw [← hM]
      exact dvd_mul_of_dvd_right hs_dvd_P ak
    have hle_i : i * ak ≤ (∏ a ∈ A, a) * l + r :=
      le_trans (Nat.mul_le_mul_right ak hi.1.le) hle_P
    have hndvd : ¬ s ∣ ((∏ a ∈ A, a) * l + r - i * ak) := by
      intro hd
      apply hi.2
      have hdZ : (s : ℤ) ∣ (((∏ a ∈ A, a) * l + r - i * ak : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hd
      rw [Int.ofNat_sub hle_i] at hdZ
      push_cast at hdZ
      have hmZ : (s : ℤ) ∣ (∏ a ∈ A, (a : ℤ)) * (l : ℤ) := by
        rw [← Nat.cast_prod]
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hs_dvd_M) (l : ℤ)
      have hdecomp : ((∏ a ∈ A, (a : ℤ)) * (l : ℤ) + (r : ℤ) - (i : ℤ) * (ak : ℤ)) =
          (∏ a ∈ A, (a : ℤ)) * (l : ℤ) + ((r : ℤ) - (i : ℤ) * (ak : ℤ)) := by ring
      rw [hdecomp] at hdZ
      exact (Int.dvd_add_right hmZ).mp hdZ
    rw [hdiv, ite_eq_right hndvd]
  rw [hzero, add_zero]

/-- Inductive-step difference equation in `ℤ` for `1 ≤ l`: removing `ak ∈ A` yields a sum over
`i < ∏ b ∈ A.erase ak, b` filtered by `s ∣ r - i * ak`, where `s = (A.erase ak).gcd id`. -/
theorem partCount_diff_eq_sum_dvd {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    {ak : ℕ} (hak : ak ∈ A) (hB : (A.erase ak).Nonempty) {l : ℕ} (hl : 1 ≤ l) (r : ℕ) :
    (partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r) : ℤ) -
        (partCount (A : Set ℕ) ((∏ a ∈ A, a) * (l - 1) + r) : ℤ) =
      ∑ i ∈ (Finset.range (∏ b ∈ A.erase ak, b)).filter
          (fun i ↦ (((A.erase ak).gcd id : ℕ) : ℤ) ∣
            ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ))),
        (partCount ((A.erase ak : Finset ℕ) : Set ℕ) ((∏ a ∈ A, a) * l + r - i * ak) : ℤ) := by
  have h := partCount_diff_aux hpos hak hB hl r
  have hZ := congrArg (fun n : ℕ ↦ (n : ℤ)) h
  rw [Nat.cast_add, Nat.cast_sum] at hZ
  linarith

/-- Subtraction-free additive inductive difference equation at step `l + 1`:
$p_A(M(l + 1) + r) = p_A(M l + r) +
\sum_{i < P,\, s \mid (r - i a_k)} p_B(M(l + 1) + r - i a_k)$. -/
theorem partCount_succ_mul_add_eq_sum_dvd {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    {ak : ℕ} (hak : ak ∈ A) (hB : (A.erase ak).Nonempty) (l r : ℕ) :
    partCount (A : Set ℕ) ((∏ a ∈ A, a) * (l + 1) + r) =
      partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r) +
        ∑ i ∈ (Finset.range (∏ b ∈ A.erase ak, b)).filter
            (fun i ↦ (((A.erase ak).gcd id : ℕ) : ℤ) ∣
              ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ))),
          partCount ((A.erase ak : Finset ℕ) : Set ℕ) ((∏ a ∈ A, a) * (l + 1) + r - i * ak) := by
  simpa only [Nat.add_sub_cancel] using
    partCount_diff_aux hpos hak hB (show 1 ≤ l + 1 from Nat.succ_pos l) r

/-- Euclidean division specification for the GCD-scaled inductive step: when `P = s ^ k * P'` with
`1 ≤ k`, `0 < ak`, `0 < s`, `0 < P'`, `i < P`, `1 ≤ l`, and `(s : ℤ) ∣ r - i * ak`, dividing
`ak * P * l + r - i * ak` by `s` yields `P' * Q.toNat + r'` with `r' < P'`, `0 ≤ Q`, and
`s ∣ (ak * P * l + r - i * ak)`. -/
theorem ediv_emod_scaled_spec {P P' ak s k l r i : ℕ} (hP : P = s ^ k * P')
    (hk : 1 ≤ k) (hak : 0 < ak) (hs : 0 < s) (hP' : 0 < P') (hi : i < P) (hl : 1 ≤ l)
    (hdvd : (s : ℤ) ∣ ((r : ℤ) - (i : ℤ) * (ak : ℤ))) :
    let m : ℤ := ((r : ℤ) - (i : ℤ) * (ak : ℤ)) / (s : ℤ)
    let q : ℤ := m / (P' : ℤ)
    let r' : ℕ := (m % (P' : ℤ)).toNat
    let Q : ℤ := (ak * s ^ (k - 1) * l : ℤ) + q
    r' < P' ∧ 0 ≤ Q ∧
      (ak * P * l + r - i * ak) / s = P' * Q.toNat + r' ∧
      s ∣ (ak * P * l + r - i * ak) := by
  intro m q r' Q
  have hP'Z : (0 : ℤ) < (P' : ℤ) := Int.natCast_pos.mpr hP'
  have hP'0 : (P' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hP'.ne'
  have hr'_lt : r' < P' := by
    have hnonneg : 0 ≤ m % (P' : ℤ) := Int.emod_nonneg m hP'0
    have hlt := Int.emod_lt_of_pos m hP'Z
    exact Int.ofNat_lt.mp (by rwa [show (r' : ℤ) = m % (P' : ℤ) from Int.toNat_of_nonneg hnonneg])
  have hsk : s ^ k = s * s ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one, mul_comm]
  have hdecomp_m : (r : ℤ) - (i : ℤ) * (ak : ℤ) = (s : ℤ) * m := by
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hm_eq : m = (P' : ℤ) * q + (r' : ℤ) := by
    dsimp only [r', q]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg m hP'0), Int.mul_ediv_add_emod]
  have hle_i : i * ak ≤ ak * P * l + r := by
    calc i * ak ≤ P * ak := Nat.mul_le_mul_right ak hi.le
      _ = ak * P * 1 := by rw [mul_comm, mul_one]
      _ ≤ ak * P * l := Nat.mul_le_mul_left _ hl
      _ ≤ ak * P * l + r := Nat.le_add_right _ r
  have hpos_num : (0 : ℤ) < ((ak * P * l + r - i * ak : ℕ) : ℤ) := by
    have hlt : i * ak < ak * P * l + r := by
      have h1 : i * ak < P * ak := Nat.mul_lt_mul_of_pos_right hi hak
      have h2 : P * ak ≤ ak * P * l + r := by
        calc P * ak = ak * P * 1 := by rw [mul_comm, mul_one]
          _ ≤ ak * P * l := Nat.mul_le_mul_left _ hl
          _ ≤ ak * P * l + r := Nat.le_add_right _ r
      exact lt_of_lt_of_le h1 h2
    exact Int.natCast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hnum_eq : ((ak * P * l + r - i * ak : ℕ) : ℤ) =
      (s : ℤ) * ((P' : ℤ) * Q + (r' : ℤ)) := by
    rw [Int.ofNat_sub hle_i]
    push_cast
    have hPZ : (P : ℤ) = (s : ℤ) * (s : ℤ) ^ (k - 1) * (P' : ℤ) := by
      exact_mod_cast hP.trans (by rw [hsk, mul_assoc])
    calc (ak : ℤ) * (P : ℤ) * (l : ℤ) + (r : ℤ) - (i : ℤ) * (ak : ℤ)
        = (s : ℤ) * ((P' : ℤ) * ((ak : ℤ) * (s : ℤ) ^ (k - 1) * (l : ℤ))) +
            ((r : ℤ) - (i : ℤ) * (ak : ℤ)) := by rw [hPZ]; ring
      _ = (s : ℤ) * ((P' : ℤ) * ((ak : ℤ) * (s : ℤ) ^ (k - 1) * (l : ℤ)) + m) := by
          rw [hdecomp_m, mul_add]
      _ = (s : ℤ) * ((P' : ℤ) * Q + (r' : ℤ)) := by
          rw [hm_eq]
          dsimp only [Q]
          ring
  have hsZ : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs
  have hinner_pos : 0 < (P' : ℤ) * Q + (r' : ℤ) := by
    rw [hnum_eq] at hpos_num
    exact (mul_pos_iff_of_pos_left hsZ).mp hpos_num
  have hQ_nonneg : 0 ≤ Q := by
    by_contra hneg
    have hQ_le : Q ≤ -1 := by linarith
    have hr'_ltZ : (r' : ℤ) < (P' : ℤ) := Int.ofNat_lt.mpr hr'_lt
    nlinarith
  have hdvd_num : s ∣ (ak * P * l + r - i * ak) := by
    rw [← Int.natCast_dvd_natCast, hnum_eq]
    exact dvd_mul_right _ _
  have hdiv_num : (ak * P * l + r - i * ak) / s = P' * Q.toNat + r' := by
    refine Nat.eq_of_mul_eq_mul_left hs ?_
    rw [Nat.mul_div_cancel' hdvd_num]
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, hnum_eq]
    congr 1
    push_cast
    rw [Int.toNat_of_nonneg hQ_nonneg]
  exact ⟨hr'_lt, hQ_nonneg, hdiv_num, hdvd_num⟩

private lemma partCount_diff_scaled_aux {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    {ak : ℕ} (hak : ak ∈ A) (hB : (A.erase ak).Nonempty) {l : ℕ} (hl : 1 ≤ l) (r : ℕ) :
    let B := A.erase ak
    let P := ∏ b ∈ B, b
    let s := B.gcd id
    let B' := B.image (· / s)
    let P' := ∏ b' ∈ B', b'
    partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r) =
      partCount (A : Set ℕ) ((∏ a ∈ A, a) * (l - 1) + r) +
        ∑ i ∈ (Finset.range P).filter (fun i ↦ (s : ℤ) ∣ ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ))),
          partCount (B' : Set ℕ)
            (P' * ((ak * s ^ (B.card - 1) * l : ℤ) +
                (((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) / (P' : ℤ)).toNat +
              ((((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) % (P' : ℤ)).toNat) := by
  intro B P s B' P'
  have hmain := partCount_diff_aux hpos hak hB hl r
  rw [hmain]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hi
  have hposB : ∀ b ∈ B, 0 < b := fun b hb ↦ hpos b (Finset.mem_of_mem_erase hb)
  have ⟨hs_pos, hP_eq, _⟩ := prod_erase_eq_pow_mul_prod_image hB hposB
  have hposB' : ∀ b' ∈ B', 0 < b' := fun b' hb' ↦ pos_of_mem_image_div_gcd hposB hb'
  have hP'_pos : 0 < P' := Finset.prod_pos hposB'
  have hk1 : 1 ≤ B.card := Finset.card_pos.mpr hB
  have hM : ak * P = ∏ a ∈ A, a := Finset.mul_prod_erase A id hak
  have hspec := ediv_emod_scaled_spec hP_eq hk1 (hpos ak hak) hs_pos hP'_pos hi.1 hl hi.2
  rw [partCount_eq_div_gcd hB hposB, ← hM]
  dsimp only at hspec
  rw [ite_eq_left hspec.2.2.2, hspec.2.2.1]

/-- GCD-scaled inductive-step difference equation in `ℤ` for `1 ≤ l`:
$p_A(M l + r) - p_A(M(l - 1) + r) = \sum_{i < P,\, s \mid (r - i a_k)}
p_{B'}(P'(a_k s^{|B| - 1} l + q_i) + r_i)$. -/
theorem partCount_diff_eq_sum_scaled {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    {ak : ℕ} (hak : ak ∈ A) (hB : (A.erase ak).Nonempty) {l : ℕ} (hl : 1 ≤ l) (r : ℕ) :
    let B := A.erase ak
    let P := ∏ b ∈ B, b
    let s := B.gcd id
    let B' := B.image (· / s)
    let P' := ∏ b' ∈ B', b'
    (partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r) : ℤ) -
        (partCount (A : Set ℕ) ((∏ a ∈ A, a) * (l - 1) + r) : ℤ) =
      ∑ i ∈ (Finset.range P).filter (fun i ↦ (s : ℤ) ∣ ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ))),
        (partCount (B' : Set ℕ)
          (P' * ((ak * s ^ (B.card - 1) * l : ℤ) +
              (((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) / (P' : ℤ)).toNat +
            ((((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) % (P' : ℤ)).toNat) : ℤ) := by
  intro B P s B' P'
  have h := partCount_diff_scaled_aux hpos hak hB hl r
  have hZ := congrArg (fun n : ℕ ↦ (n : ℤ)) h
  rw [Nat.cast_add, Nat.cast_sum] at hZ
  exact sub_eq_iff_eq_add.mpr (hZ.trans (add_comm _ _))

/-- Subtraction-free additive GCD-scaled inductive difference equation at step `l + 1` for a
positive finite set `A` and `ak ∈ A` with `(A.erase ak).Nonempty`:
$p_A(M(l + 1) + r) = p_A(M l + r) + \sum_{i < P,\, s \mid (r - i a_k)}
p_{B'}(P'(a_k s^{|B| - 1}(l + 1) + q_i) + r_i)$. -/
theorem partCount_succ_mul_add_eq_sum_scaled {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    {ak : ℕ} (hak : ak ∈ A) (hB : (A.erase ak).Nonempty) (l r : ℕ) :
    let B := A.erase ak
    let P := ∏ b ∈ B, b
    let s := B.gcd id
    let B' := B.image (· / s)
    let P' := ∏ b' ∈ B', b'
    partCount (A : Set ℕ) ((∏ a ∈ A, a) * (l + 1) + r) =
      partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r) +
        ∑ i ∈ (Finset.range P).filter (fun i ↦ (s : ℤ) ∣ ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ))),
          partCount (B' : Set ℕ)
            (P' * ((ak * s ^ (B.card - 1) * (l + 1) : ℤ) +
                (((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) / (P' : ℤ)).toNat +
              ((((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) % (P' : ℤ)).toNat) := by
  have h := partCount_diff_scaled_aux hpos hak hB (show 1 ≤ l + 1 from Nat.succ_pos l) r
  dsimp only at h ⊢
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using h

end Papers.arxiv_2509_17193

end
