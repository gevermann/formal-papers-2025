module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, Yang Zhao, "On Bass' conjecture of the small Davenport constant", arXiv:2502.13409,
https://arxiv.org/abs/2502.13409 (DOI: https://doi.org/10.1016/j.jnt.2025.06.009).
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.SmallDavenport
public import Papers.arxiv_2502_13409.Group

/-!
# Direct Product-One-Free Constructions and Small Davenport Lower Bound for $G_{m,n}$

This module formalizes the specialization criteria showing that the prime-modulus groups $G_{m,q}$
and the prime-index coprime groups $G_{p,n}$ are special cases of $G_{m,n}^\star$, proves the
necessity direction of the extremal product-one-free characterization over $G_{m,n}$ and over the
exceptional group $G_{2,3} \cong D_3$, derives the general lower bound
$m + n - 2 \le \mathsf{d}(G_{m,n})$ on the small Davenport constant, and verifies concrete
non-vacuity witnesses across prime, prime-power, and composite moduli.

## Main declarations

* `BassMetacyclicGroup.ord_prime_of_prime`,
  `BassMetacyclicGroup.ord_prime_of_prime_gcd_sub_one`,
  `BassMetacyclicGroup.ord_prime_of_prime_m_coprime`: prime-modulus $G_{m,q}$ and prime-index
  coprime $G_{p,n}$ specialization criteria for the prime-divisor order condition
  $\mathrm{ord}_q(s) = m$ across all primes $q \mid n$.
* `BassMetacyclicGroup.isProdOneFree_coset_add_replicate_y_pow`,
  `BassMetacyclicGroup.isProdOneFree_form_a`,
  `BassMetacyclicGroup.isProdOneFree_form_a_of_list`,
  `BassMetacyclicGroup.isProdOneFree_replicate_x_add_replicate_y`: product-one-freeness of
  sequences of the form $(x^a y^{b_1}) \cdots (x^a y^{b_{m-1}}) \cdot (y^c)^{[n-1]}$ with
  $\gcd(a, m) = \gcd(c, n) = 1$, including the canonical sequence $x^{[m-1]} \cdot y^{[n-1]}$.
* `BassMetacyclicGroup.le_smallDavenport`: unconditional lower bound
  $m + n - 2 \le \mathsf{d}(G_{m,n})$ for all positive $m, n$ with $s^m \equiv 1 \pmod n$.
* `BassMetacyclicGroup.isProdOneFree_g23_reflections`,
  `BassMetacyclicGroup.isProdOneFree_g23_coset_rep`,
  `BassMetacyclicGroup.isProdOneFree_of_mulEquiv_g23_forms`,
  `BassMetacyclicGroup.isProdOneFree_g23_forms_general`,
  `BassMetacyclicGroup.isProdOneFree_g23_forms_of_orderOf`: product-one-freeness of the
  exceptional $G_{2,3}$ sequences $x \cdot xy \cdot xy^2$ and $xy^b \cdot (y^c)^{[2]}$.
* `BassMetacyclicGroup.witness23_le_smallDavenport`,
  `BassMetacyclicGroup.witness37_ord_prime_via_prime`,
  `BassMetacyclicGroup.witness37_le_smallDavenport`,
  `BassMetacyclicGroup.witness29_ord_prime_via_coprime`,
  `BassMetacyclicGroup.witness29_le_smallDavenport`,
  `BassMetacyclicGroup.witness3_133_ord_prime_via_coprime`,
  `BassMetacyclicGroup.witness3_133_isProdOneFree_form_a`,
  `BassMetacyclicGroup.witness3_133_le_smallDavenport`: concrete intended-domain checks on
  $(2, 3, -1)$, $(3, 7, 2)$, $(2, 9, -1)$, and $(3, 133, 11)$.

## Source correspondence

* Guoqing Wang, Yang Zhao, *On Bass' conjecture of the small Davenport constant*,
  `arXiv:2502.13409`:
  * Introductory specialization remark (`main.tex`, line 143):
    `BassMetacyclicGroup.ord_prime_of_prime`,
    `BassMetacyclicGroup.ord_prime_of_prime_gcd_sub_one`,
    `BassMetacyclicGroup.ord_prime_of_prime_m_coprime`.
  * `\label{d(Gmnstar)}` (lower bound $\mathsf{d}(G_{m,n}) \ge m + n - 2$, `main.tex`, line 318):
    `BassMetacyclicGroup.isProdOneFree_replicate_x_add_replicate_y`,
    `BassMetacyclicGroup.le_smallDavenport`.
  * `\label{inversed(G)}` (necessity of forms (a) and (b), `main.tex`, lines 132–140, 330–335):
    `BassMetacyclicGroup.isProdOneFree_coset_add_replicate_y_pow`,
    `BassMetacyclicGroup.isProdOneFree_form_a`,
    `BassMetacyclicGroup.isProdOneFree_form_a_of_list`,
    `BassMetacyclicGroup.isProdOneFree_g23_reflections`,
    `BassMetacyclicGroup.isProdOneFree_g23_coset_rep`,
    `BassMetacyclicGroup.isProdOneFree_of_mulEquiv_g23_forms`,
    `BassMetacyclicGroup.isProdOneFree_g23_forms_general`,
    `BassMetacyclicGroup.isProdOneFree_g23_forms_of_orderOf`.
-/

public section

namespace Papers.arxiv_2502_13409

namespace BassMetacyclicGroup

/-! ### 1. Specialization Criteria for the Prime-Divisor Order Condition -/

section Specializations

/-- When the modulus `q` is prime and `orderOf (s : ZMod q) = m`, every prime divisor `q'` of `q`
automatically satisfies `orderOf (s : ZMod q') = m`, showing that prime-modulus groups $G_{m,q}$
are special cases of $G_{m,n}^\star$. -/
theorem ord_prime_of_prime {m q : ℕ} {s : ℤ} (hq : q.Prime) (hord : orderOf (s : ZMod q) = m) :
    ∀ q' : ℕ, q'.Prime → q' ∣ q → orderOf (s : ZMod q') = m := by
  intro q' hq' hq'q
  have hEq : q' = q := (Nat.prime_dvd_prime_iff_eq hq' hq).mp hq'q
  subst hEq
  exact hord

/-- When `p` is prime, `(s : ZMod n) ^ p = 1`, and $\gcd(s - 1, n) = 1$, every prime divisor `q`
of `n` satisfies `orderOf (s : ZMod q) = p`. -/
theorem ord_prime_of_prime_gcd_sub_one {p n : ℕ} {s : ℤ} (hp : p.Prime)
    (hs : (s : ZMod n) ^ p = 1) (hgcd : Int.gcd (s - 1) n = 1) :
    ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = p := by
  intro q hq hqn
  have hpow : (s : ZMod q) ^ p = 1 := by
    have hcast := congrArg (ZMod.castHom hqn (ZMod q)) hs
    rwa [map_pow, map_intCast, map_one] at hcast
  have hdvd : orderOf (s : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
  · exfalso
    have hs1 : (s : ZMod q) = 1 := orderOf_eq_one_iff.mp h1
    have hzero : ((s - 1 : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_sub, Int.cast_one, hs1, sub_self]
    have hqs : (q : ℤ) ∣ s - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - 1) q).mp hzero
    have hqn_int : (q : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hqn
    have hq_gcd : q ∣ Int.gcd (s - 1) (n : ℤ) := Int.dvd_gcd hqs hqn_int
    rw [hgcd] at hq_gcd
    exact hq.not_dvd_one hq_gcd
  · exact hp_eq

/-- When `p` is prime, `(s : ZMod n) ^ p = 1`, and $\gcd((s - 1) p, n) = 1$, every prime divisor
`q` of `n` satisfies `orderOf (s : ZMod q) = p`, showing that prime-index groups $G_{p,n}$ with
$\gcd((s - 1) p, n) = 1$ are special cases of $G_{m,n}^\star$. -/
theorem ord_prime_of_prime_m_coprime {p n : ℕ} {s : ℤ} (hp : p.Prime)
    (hs : (s : ZMod n) ^ p = 1) (hgcd : Int.gcd ((s - 1) * (p : ℤ)) n = 1) :
    ∀ q : ℕ, q.Prime → q ∣ n → orderOf (s : ZMod q) = p := by
  refine ord_prime_of_prime_gcd_sub_one hp hs ?_
  apply Nat.eq_one_of_dvd_one
  rw [← hgcd]
  exact Int.dvd_gcd
    (dvd_trans (Int.gcd_dvd_left (s - 1) (n : ℤ)) (dvd_mul_right (s - 1) (p : ℤ)))
    (Int.gcd_dvd_right (s - 1) (n : ℤ))

end Specializations

/-! ### 2. General Product-One-Free Constructions and Small Davenport Lower Bound -/

section FormA

private lemma exists_add_of_le_add {α : Type*} {T S₁ S₂ : Multiset α} (h : T ≤ S₁ + S₂) :
    ∃ T₁ ≤ S₁, ∃ T₂ ≤ S₂, T = T₁ + T₂ := by
  classical
  refine ⟨T ∩ S₁, Multiset.inter_le_right, T - T ∩ S₁, ?_,
    (add_tsub_cancel_of_le Multiset.inter_le_left).symm⟩
  rw [Multiset.le_iff_count] at h ⊢
  intro z
  have hz := h z
  rw [Multiset.count_add] at hz
  rw [Multiset.count_sub, Multiset.count_inter]
  omega

/-- Over `BassMetacyclicGroup m n s hs`, adding any multiset `W` of cardinality at most `m - 1`
contained in a generating coset `x ^ a N` (`Nat.Coprime a m`) to `replicate (n - 1) (y ^ c)`
(`Nat.Coprime c n`) yields a product-one-free sequence. -/
theorem isProdOneFree_coset_add_replicate_y_pow {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1} {a c : ℕ} (ha : Nat.Coprime a m) (hc : Nat.Coprime c n)
    {W : Multiset (BassMetacyclicGroup m n s hs)} (hWcard : W.card ≤ m - 1)
    (hWcoset : ∀ g ∈ W, quotientHom m n s hs g = quotientHom m n s hs (x m n s hs ^ a)) :
    (W + Multiset.replicate (n - 1) (y m n s hs ^ c)).IsProdOneFree := by
  rw [Multiset.isProdOneFree_iff_forall_subseq]
  intro T hT hTne hT1
  obtain ⟨T₁, hT₁, T₂, hT₂, rfl⟩ := exists_add_of_le_add hT
  by_cases hT₁_ne : T₁ = 0
  · subst hT₁_ne
    rw [zero_add] at hTne hT1
    have hT₂_rep : T₂ = Multiset.replicate T₂.card (y m n s hs ^ c) :=
      Multiset.eq_replicate.mpr ⟨rfl, fun g hg ↦
        Multiset.eq_of_mem_replicate (Multiset.mem_of_le hT₂ hg)⟩
    rw [hT₂_rep, Multiset.isProdOne_replicate, ← pow_mul] at hT1
    have hdvd_mul : orderOf (y m n s hs) ∣ c * T₂.card := orderOf_dvd_of_pow_eq_one hT1
    rw [orderOf_y] at hdvd_mul
    have hdvd : n ∣ T₂.card := hc.symm.dvd_of_dvd_mul_left hdvd_mul
    have hpos : 0 < T₂.card := Multiset.card_pos.mpr hTne
    have hge : n ≤ T₂.card := Nat.le_of_dvd hpos hdvd
    have hle : T₂.card ≤ n - 1 :=
      (Multiset.card_le_card hT₂).trans_eq (Multiset.card_replicate (n - 1) _)
    have hn_pos : 0 < n := NeZero.pos n
    omega
  · let ψ : BassMetacyclicGroup m n s hs →* Multiplicative (ZMod m) :=
      (quotientEquiv m n s hs).toMonoidHom.comp (quotientHom m n s hs)
    have hmap1 : ((T₁ + T₂).map ψ).IsProdOne := hT1.map ψ
    rw [Multiset.isProdOne_iff_prod_eq_one, Multiset.map_add, Multiset.prod_add] at hmap1
    have hT₁_map : T₁.map ψ =
        Multiset.replicate T₁.card (Multiplicative.ofAdd (1 : ZMod m) ^ a) := by
      rw [Multiset.eq_replicate]
      refine ⟨Multiset.card_map ψ T₁, fun z hz ↦ ?_⟩
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hz
      have hqg : quotientHom m n s hs g = quotientHom m n s hs (x m n s hs ^ a) :=
        hWcoset g (Multiset.mem_of_le hT₁ hg)
      change quotientEquiv m n s hs (quotientHom m n s hs g) = _
      rw [hqg, map_pow, map_pow, quotientEquiv_quotientHom, right_x]
    have hT₂_map : T₂.map ψ = Multiset.replicate T₂.card 1 := by
      rw [Multiset.eq_replicate]
      refine ⟨Multiset.card_map ψ T₂, fun z hz ↦ ?_⟩
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hz
      have hgy : g = y m n s hs ^ c :=
        Multiset.eq_of_mem_replicate (Multiset.mem_of_le hT₂ hg)
      change quotientEquiv m n s hs (quotientHom m n s hs g) = 1
      rw [hgy, map_pow, quotientHom_y_eq_one, one_pow, map_one]
    rw [hT₁_map, hT₂_map, Multiset.prod_replicate, Multiset.prod_replicate, one_pow, mul_one,
      ← pow_mul] at hmap1
    have hord1 : orderOf (Multiplicative.ofAdd (1 : ZMod m)) = m := by
      change addOrderOf (1 : ZMod m) = m
      exact ZMod.addOrderOf_one m
    have hdvd_mul : orderOf (Multiplicative.ofAdd (1 : ZMod m)) ∣ a * T₁.card :=
      orderOf_dvd_of_pow_eq_one hmap1
    rw [hord1] at hdvd_mul
    have hdvd : m ∣ T₁.card := ha.symm.dvd_of_dvd_mul_left hdvd_mul
    have hpos : 0 < T₁.card := Multiset.card_pos.mpr hT₁_ne
    have hge : m ≤ T₁.card := Nat.le_of_dvd hpos hdvd
    have hle : T₁.card ≤ m - 1 := (Multiset.card_le_card hT₁).trans hWcard
    have hm_pos : 0 < m := NeZero.pos m
    omega

/-- Necessity of the general extremal product-one-free form over `BassMetacyclicGroup m n s hs`:
for any `a, c : ℕ` with `Nat.Coprime a m` and `Nat.Coprime c n` and any exponent tuple
`b : Fin (m - 1) → ℕ`, the sequence
$(x^a y^{b_1}) \cdots (x^a y^{b_{m-1}}) \cdot (y^c)^{[n-1]}$ is product-one-free. -/
theorem isProdOneFree_form_a {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1} {a c : ℕ} (ha : Nat.Coprime a m) (hc : Nat.Coprime c n)
    (b : Fin (m - 1) → ℕ) :
    ((Finset.univ.val.map fun i : Fin (m - 1) ↦ x m n s hs ^ a * y m n s hs ^ b i) +
      Multiset.replicate (n - 1) (y m n s hs ^ c)).IsProdOneFree := by
  refine isProdOneFree_coset_add_replicate_y_pow ha hc ?_ ?_
  · rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  · intro g hg
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hg
    rw [map_mul, map_pow (quotientHom m n s hs) (y m n s hs), quotientHom_y_eq_one, one_pow,
      mul_one]

/-- List-indexed variant of `BassMetacyclicGroup.isProdOneFree_form_a` for any list `bs : List ℕ`
of length at most `m - 1`. -/
theorem isProdOneFree_form_a_of_list {m n : ℕ} {s : ℤ} [NeZero m] [NeZero n]
    {hs : (s : ZMod n) ^ m = 1} {a c : ℕ} (ha : Nat.Coprime a m) (hc : Nat.Coprime c n)
    {bs : List ℕ} (hbs : bs.length ≤ m - 1) :
    (Multiset.ofList (bs.map fun b ↦ x m n s hs ^ a * y m n s hs ^ b) +
      Multiset.replicate (n - 1) (y m n s hs ^ c)).IsProdOneFree := by
  refine isProdOneFree_coset_add_replicate_y_pow ha hc ?_ ?_
  · rw [Multiset.coe_card, List.length_map]
    exact hbs
  · intro g hg
    rw [Multiset.mem_coe, List.mem_map] at hg
    obtain ⟨b, -, rfl⟩ := hg
    rw [map_mul, map_pow (quotientHom m n s hs) (y m n s hs), quotientHom_y_eq_one, one_pow,
      mul_one]

/-- Canonical product-one-free witness $S_0 = x^{[m-1]} \cdot y^{[n-1]}$ of cardinality
$m + n - 2$ over `BassMetacyclicGroup m n s hs`. -/
theorem isProdOneFree_replicate_x_add_replicate_y (m n : ℕ) (s : ℤ) [NeZero m] [NeZero n]
    (hs : (s : ZMod n) ^ m = 1) :
    (Multiset.replicate (m - 1) (x m n s hs) +
      Multiset.replicate (n - 1) (y m n s hs)).IsProdOneFree := by
  have h := isProdOneFree_form_a (hs := hs) (Nat.coprime_one_left m) (Nat.coprime_one_left n)
    (fun _ ↦ 0)
  have hleft : (Finset.univ.val.map fun _ : Fin (m - 1) ↦
      x m n s hs ^ 1 * y m n s hs ^ 0) = Multiset.replicate (m - 1) (x m n s hs) := by
    simp
  rwa [hleft, pow_one] at h

/-- General lower bound $m + n - 2 \le \mathsf{d}(G_{m,n})$ on the small Davenport constant of
`BassMetacyclicGroup m n s hs` for all positive integers `m, n`. -/
theorem le_smallDavenport (m n : ℕ) (s : ℤ) [NeZero m] [NeZero n] (hs : (s : ZMod n) ^ m = 1) :
    m + n - 2 ≤ Group.smallDavenport (BassMetacyclicGroup m n s hs) := by
  have : Finite (BassMetacyclicGroup m n s hs) :=
    Nat.finite_of_card_ne_zero
      (by rw [nat_card]; exact mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  have hfree := isProdOneFree_replicate_x_add_replicate_y m n s hs
  have hle := Group.card_le_smallDavenport_of_isProdOneFree hfree
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at hle
  have hm : 1 ≤ m := NeZero.pos m
  have hn : 1 ≤ n := NeZero.pos n
  omega

end FormA

/-! ### 3. Exceptional $G_{2,3}$ Product-One-Free Constructions -/

section G23Forms

/-- In the canonical exceptional group `G23`, the three-reflection sequence
$x \cdot xy \cdot xy^2$ is product-one-free. -/
theorem isProdOneFree_g23_reflections :
    (x 2 3 (-1) (by decide) ::ₘ
      (x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide)) ::ₘ
      (x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide) ^ 2) ::ₘ 0).IsProdOneFree := by
  rw [← Multiset.isProdOneFree_map_mulEquiv_iff g23MulEquivDihedralThree]
  simp only [Multiset.map_cons, Multiset.map_zero, map_mul, map_pow,
    g23MulEquivDihedralThree_x, g23MulEquivDihedralThree_y]
  have h1 : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 = DihedralGroup.sr 1 := by decide
  have h2 : DihedralGroup.sr (0 : ZMod 3) * DihedralGroup.r 1 ^ 2 = DihedralGroup.sr 2 := by
    decide
  rw [h1, h2]
  exact Multiset.isProdOneFree_dihedral_three_reflections

/-- In `G23`, for any `b : ℕ` and any `c : ℕ` coprime to `3`, the sequence
$xy^b \cdot (y^c)^{[2]}$ is product-one-free. -/
theorem isProdOneFree_g23_coset_rep (b : ℕ) {c : ℕ} (hc : Nat.Coprime c 3) :
    ((x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide) ^ b) ::ₘ
      Multiset.replicate 2 (y 2 3 (-1) (by decide) ^ c)).IsProdOneFree := by
  have h := isProdOneFree_coset_add_replicate_y_pow (m := 2) (n := 3) (s := -1)
    (hs := by decide) (a := 1) (c := c) (by decide) hc
    (W := {x 2 3 (-1) _ * y 2 3 (-1) _ ^ b}) (by simp)
    (fun g hg ↦ by
      rw [Multiset.mem_singleton.mp hg, map_mul,
        map_pow (quotientHom 2 3 (-1) _) (y 2 3 (-1) _),
        quotientHom_y_eq_one, one_pow, mul_one, pow_one])
  rwa [Multiset.singleton_add] at h

/-- Isomorphism transfer of the two exceptional $G_{2,3}$ product-one-free forms along an
isomorphism `e : BassMetacyclicGroup m n s hs ≃* G23`. -/
theorem isProdOneFree_of_mulEquiv_g23_forms {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} (e : BassMetacyclicGroup m n s hs ≃* G23)
    {S : Multiset (BassMetacyclicGroup m n s hs)}
    (hS : S.map e =
        x 2 3 (-1) (by decide) ::ₘ
          (x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide)) ::ₘ
          (x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide) ^ 2) ::ₘ 0 ∨
      ∃ b c : ℕ, Nat.Coprime c 3 ∧
        S.map e =
          (x 2 3 (-1) (by decide) * y 2 3 (-1) (by decide) ^ b) ::ₘ
            Multiset.replicate 2 (y 2 3 (-1) (by decide) ^ c)) :
    S.IsProdOneFree := by
  rw [← Multiset.isProdOneFree_map_mulEquiv_iff e]
  rcases hS with hrefl | ⟨b, c, hc, hcos⟩
  · rw [hrefl]
    exact isProdOneFree_g23_reflections
  · rw [hcos]
    exact isProdOneFree_g23_coset_rep b hc

/-- General $G_{2,3}$ necessity for `BassMetacyclicGroup 2 3 s hs` whenever
`(s : ZMod 3) = -1` (without requiring `s = -1` as an integer): both $x \cdot xy \cdot xy^2$
and $xy^b \cdot (y^c)^{[2]}$ (`Nat.Coprime c 3`) are product-one-free. -/
theorem isProdOneFree_g23_forms_general {s : ℤ} {hs : (s : ZMod 3) ^ 2 = 1}
    (hs_neg : (s : ZMod 3) = -1) {S : Multiset (BassMetacyclicGroup 2 3 s hs)}
    (hS : S =
        x 2 3 s hs ::ₘ (x 2 3 s hs * y 2 3 s hs) ::ₘ
          (x 2 3 s hs * y 2 3 s hs ^ 2) ::ₘ 0 ∨
      ∃ b c : ℕ, Nat.Coprime c 3 ∧
        S = (x 2 3 s hs * y 2 3 s hs ^ b) ::ₘ Multiset.replicate 2 (y 2 3 s hs ^ c)) :
    S.IsProdOneFree := by
  let e : BassMetacyclicGroup 2 3 s hs ≃* G23 :=
    mulEquivOfZModEq hs (by decide) (by rw [hs_neg]; decide)
  refine isProdOneFree_of_mulEquiv_g23_forms e ?_
  rcases hS with rfl | ⟨b, c, hc, rfl⟩
  · left
    simp [e]
  · right
    refine ⟨b, c, hc, ?_⟩
    simp [e]

/-- General $G_{2,3}$ necessity inside `BassMetacyclicGroup m n s hs` when `m = 2`, `n = 3`,
and `orderOf (s : ZMod 3) = 2`: both $x \cdot xy \cdot xy^2$ and $xy^b \cdot (y^c)^{[2]}$
(`Nat.Coprime c 3`) are product-one-free. -/
theorem isProdOneFree_g23_forms_of_orderOf {m n : ℕ} {s : ℤ} [NeZero m]
    {hs : (s : ZMod n) ^ m = 1} (hm : m = 2) (hn : n = 3) (hord : orderOf (s : ZMod 3) = 2)
    {S : Multiset (BassMetacyclicGroup m n s hs)}
    (hS : S =
        x m n s hs ::ₘ (x m n s hs * y m n s hs) ::ₘ
          (x m n s hs * y m n s hs ^ 2) ::ₘ 0 ∨
      ∃ b c : ℕ, Nat.Coprime c 3 ∧
        S = (x m n s hs * y m n s hs ^ b) ::ₘ Multiset.replicate 2 (y m n s hs ^ c)) :
    S.IsProdOneFree := by
  subst hm
  subst hn
  have hs_neg : (s : ZMod 3) = -1 := by
    have hcases : (s : ZMod 3) = 0 ∨ (s : ZMod 3) = 1 ∨ (s : ZMod 3) = 2 := by
      generalize (s : ZMod 3) = z
      fin_cases z
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    rcases hcases with h0 | h1 | h2
    · rw [h0] at hord
      have ho0 : orderOf (0 : ZMod 3) = 0 := orderOf_zero (ZMod 3)
      omega
    · rw [h1] at hord
      have ho1 : orderOf (1 : ZMod 3) = 1 := orderOf_one
      omega
    · rw [h2]
      decide
  exact isProdOneFree_g23_forms_general hs_neg hS

end G23Forms

/-! ### 4. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete small Davenport lower bound $3 \le \mathsf{d}(G_{2,3})$ on $(m, n, s) = (2, 3, -1)$. -/
theorem witness23_le_smallDavenport : 3 ≤ Group.smallDavenport G23 :=
  le_smallDavenport 2 3 (-1) (by decide)

/-- Concrete verification of `ord_prime_of_prime` on the non-dihedral prime-modulus witness
$(m, n, s) = (3, 7, 2)$. -/
theorem witness37_ord_prime_via_prime :
    ∀ q : ℕ, q.Prime → q ∣ 7 → orderOf ((2 : ℤ) : ZMod q) = 3 :=
  ord_prime_of_prime (by decide) witness37_orderOf_n

/-- Concrete small Davenport lower bound $8 \le \mathsf{d}(G_{3,7}^\star)$ on
$(m, n, s) = (3, 7, 2)$. -/
theorem witness37_le_smallDavenport :
    8 ≤ Group.smallDavenport
      (BassMetacyclicGroup 3 7 2 (pow_eq_one_of_orderOf_eq witness37_orderOf_n)) :=
  le_smallDavenport 3 7 2 (pow_eq_one_of_orderOf_eq witness37_orderOf_n)

/-- Concrete verification of `ord_prime_of_prime_m_coprime` on the prime-power witness
$(m, n, s) = (2, 9, -1)$ where $\gcd((-1 - 1) \cdot 2, 9) = \gcd(-4, 9) = 1$. -/
theorem witness29_ord_prime_via_coprime :
    ∀ q : ℕ, q.Prime → q ∣ 9 → orderOf ((-1 : ℤ) : ZMod q) = 2 :=
  ord_prime_of_prime_m_coprime Nat.prime_two
    (pow_eq_one_of_orderOf_eq witness29_orderOf_n) (by decide)

/-- Concrete small Davenport lower bound $9 \le \mathsf{d}(G_{2,9}^\star)$ on
$(m, n, s) = (2, 9, -1)$. -/
theorem witness29_le_smallDavenport :
    9 ≤ Group.smallDavenport
      (BassMetacyclicGroup 2 9 (-1) (pow_eq_one_of_orderOf_eq witness29_orderOf_n)) :=
  le_smallDavenport 2 9 (-1) (pow_eq_one_of_orderOf_eq witness29_orderOf_n)

/-- Concrete verification of `ord_prime_of_prime_m_coprime` on the composite witness
$(m, n, s) = (3, 133, 11)$ where $\gcd((11 - 1) \cdot 3, 133) = \gcd(30, 133) = 1$. -/
theorem witness3_133_ord_prime_via_coprime :
    ∀ q : ℕ, q.Prime → q ∣ 133 → orderOf ((11 : ℤ) : ZMod q) = 3 :=
  ord_prime_of_prime_m_coprime Nat.prime_three
    (pow_eq_one_of_orderOf_eq witness3_133_orderOf_n) (by decide)

/-- Concrete nontrivial instance of `isProdOneFree_form_a` on $(m, n, s) = (3, 133, 11)$ with
$a = 2$, $c = 5$, and varying coset exponents $b = (17, 83)$. -/
theorem witness3_133_isProdOneFree_form_a :
    let hs := pow_eq_one_of_orderOf_eq witness3_133_orderOf_n
    ((Finset.univ.val.map fun i : Fin 2 ↦
        x 3 133 11 hs ^ 2 * y 3 133 11 hs ^ (if i.val = 0 then 17 else 83)) +
      Multiset.replicate 132 (y 3 133 11 hs ^ 5)).IsProdOneFree :=
  isProdOneFree_form_a (by decide) (by decide) (fun i ↦ if i.val = 0 then 17 else 83)

/-- Concrete small Davenport lower bound $134 \le \mathsf{d}(G_{3,133}^\star)$ on
$(m, n, s) = (3, 133, 11)$. -/
theorem witness3_133_le_smallDavenport :
    134 ≤ Group.smallDavenport
      (BassMetacyclicGroup 3 133 11 (pow_eq_one_of_orderOf_eq witness3_133_orderOf_n)) :=
  le_smallDavenport 3 133 11 (pow_eq_one_of_orderOf_eq witness3_133_orderOf_n)

end Witnesses

end BassMetacyclicGroup

end Papers.arxiv_2502_13409

end
