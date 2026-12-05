module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Spectrality of Prime Size
   Tiles", arXiv:2509.23752v7, https://arxiv.org/abs/2509.23752v7. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23752.Preliminaries

import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite Torus Lemmas: Minimal Support, Prime-Power Projection, and Derived Sets

Formalization of Lemmas 1, 3, 4, and 5 of `arXiv:2509.23752v7`:

Formalization notes: None.

- **Lemma 1 (`lmMinimal`)**: If a multiset $A$ on $\mathbb{Z}_n^d$ satisfies
  $\mathbb{Z}_n^d \setminus \{0\} \subseteq Z(\widehat{\mathbf{1}_A})$, then $\mathbf{1}_A = m
  \mathbf{1}_{\mathbb{Z}_n^d}$ for some $m \in \mathbb{N}$.
- **Lemma 3 (`lmProj`, `lmProj_finset`)**: Projection of $\widehat{\mathbf{1}_A}(x)$ from
  $\mathbb{Z}_n^d$ ($n = p^k m$, $p \nmid m$) onto $\mathbb{Z}_{p^k}^d$ at elements $x$ of order
  $p^t$ ($1 \le t \le k$), together with `exists_lift_of_addOrderOf_eq_prime_pow`.
- **Lemma 4 (`lmEquiv`)**: Cyclic-generator equivalence `cyclicGenRel`, class order
  `cyclicClassOrder`, and Galois/cyclotomic invariance of $Z(\widehat{\mathbf{1}_A})$ across
  equivalence classes in $\mathbb{Z}_n^d$.
- **Lemma 5 (`lmDerived`)**: Derived sets `IsDerivedSet` and existence of a derived set of size
  $p$ when $p$ is the smallest prime divisor of $\mathrm{ord}(E)$.
-/

@[expose] public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2509_23752

/-! ### Lemma 1 (`LmMinimal`): Multisets Annihilating `ℤ_n^d \ {0}` -/

section Lemma1

/-- Minimal-support annihilator (`LmMinimal`): let $A$ be a multiset on $\mathbb{Z}_n^d$. If
$\mathbb{Z}_n^d \setminus \{0\} \subseteq Z(\widehat{\mathbf{1}_A})$, then $\mathbf{1}_A$ is a
scalar multiple of $\mathbf{1}_{\mathbb{Z}_n^d}$, i.e.,
$\mathbf{1}_A = m \mathbf{1}_{\mathbb{Z}_n^d}$ for some $m \in \mathbb{N}$. -/
theorem lmMinimal {d n : ℕ} [NeZero n] (A : Multiset (Fin d → ZMod n))
    (hzero : (Set.univ \ {(0 : Fin d → ZMod n)}) ⊆ zeroSet (torusHat n (multisetIndC A))) :
    ∃ m : ℕ, multisetInd A = fun _ ↦ m := by
  classical
  by_contra hnot
  let m : ℕ := Finset.univ.inf' Finset.univ_nonempty fun x : Fin d → ZMod n ↦ A.count x
  obtain ⟨x₀, _, hx₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y : Fin d → ZMod n ↦ A.count y)
  have hex_ne : ∃ x₁ : Fin d → ZMod n, A.count x₁ ≠ m := by
    by_contra hall
    push Not at hall
    exact hnot ⟨m, funext hall⟩
  obtain ⟨x₁, hx₁⟩ := hex_ne
  let f : (Fin d → ZMod n) → ℂ := fun x ↦ multisetIndC A x - (m : ℂ)
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 := congrFun h0 x₁
    simp only [f, multisetIndC_apply, Pi.zero_apply, sub_eq_zero] at h1
    exact hx₁ (Nat.cast_injective h1)
  have hfx₀ : f x₀ = 0 := by
    simp only [f, multisetIndC_apply]
    rw [← hx₀, sub_self]
  have hsupp_lt : (supportSet f).card < n ^ d := by
    have hssub : supportSet f ⊂ (Finset.univ : Finset (Fin d → ZMod n)) := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      refine ⟨x₀, Finset.mem_univ x₀, ?_⟩
      rw [mem_supportSet_iff, not_not]
      exact hfx₀
    have hlt := Finset.card_lt_card hssub
    simpa [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] using hlt
  have hhat_sub : supportSet (torusHat n f) ⊆ ({0} : Finset (Fin d → ZMod n)) := by
    intro ξ hξ
    rw [mem_supportSet_iff] at hξ
    rw [Finset.mem_singleton]
    by_contra hne0
    have hhat_eq : torusHat n f ξ =
        torusHat n (multisetIndC A) ξ - (m : ℂ) * torusHat n (fun _ ↦ 1) ξ := by
      have hf_eq : f = multisetIndC A - (m : ℂ) • (fun _ : Fin d → ZMod n ↦ (1 : ℂ)) := by
        ext x; simp [f]
      rw [hf_eq, torusHat_sub, torusHat_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hA_zero : torusHat n (multisetIndC A) ξ = 0 := by
      rw [← mem_zeroSet_iff]
      exact hzero ⟨Set.mem_univ ξ, hne0⟩
    have h1_zero : torusHat n (fun _ : Fin d → ZMod n ↦ (1 : ℂ)) ξ = 0 := by
      simp only [torusHat_one, hne0, ↓reduceIte]
    rw [hA_zero, h1_zero, mul_zero, sub_zero] at hhat_eq
    exact hξ hhat_eq
  have hsupp_hat_le : (supportSet (torusHat n f)).card ≤ 1 :=
    (Finset.card_le_card hhat_sub).trans_eq (Finset.card_singleton 0)
  have hunc := uncertainty_principle hf_ne
  have hmul_le : (supportSet f).card * (supportSet (torusHat n f)).card ≤ (supportSet f).card :=
    by simpa using Nat.mul_le_mul_left (supportSet f).card hsupp_hat_le
  omega

end Lemma1

/-! ### Lemma 3 (`LmProj`): Prime-Power Projection of Fourier Transforms -/

section Lemma3

/-- Coordinatewise reduction homomorphism $\pi_q \colon \mathbb{Z}_n^d \to \mathbb{Z}_q^d$ when
$q \mid n$. -/
def projModDvd {d q n : ℕ} (hq : q ∣ n) : (Fin d → ZMod n) →+ (Fin d → ZMod q) where
  toFun x i := ZMod.castHom hq (ZMod q) (x i)
  map_zero' := by ext i; simp
  map_add' x y := by
    ext i
    exact map_add (ZMod.castHom hq (ZMod q)) (x i) (y i)

/-- Pointwise evaluation for `projModDvd`. -/
@[simp, grind =]
theorem projModDvd_apply {d q n : ℕ} (hq : q ∣ n) (x : Fin d → ZMod n) (i : Fin d) :
    projModDvd hq x i = ZMod.castHom hq (ZMod q) (x i) := rfl

/-- Canonical remainder embedding $\mathbb{Z}_q^d \to \mathbb{Z}_n^d$ mapping each residue
$y_i \in \{0, \ldots, q - 1\}$ to $(y_i.\mathrm{val} : \mathbb{Z}_n)$. -/
def remEmbed (q n : ℕ) {d : ℕ} (y : Fin d → ZMod q) : Fin d → ZMod n :=
  fun i ↦ ((y i).val : ZMod n)

/-- Pointwise evaluation for `remEmbed`. -/
@[simp, grind =]
theorem remEmbed_apply (q n : ℕ) {d : ℕ} (y : Fin d → ZMod q) (i : Fin d) :
    remEmbed q n y i = ((y i).val : ZMod n) := rfl

/-- Existence and uniqueness of $x' \in \mathbb{Z}_{p^k}^d$ satisfying
$x = m \cdot \mathrm{remEmbed}(x')$ when $n = p^k m$ and $p^k \cdot x = 0$. -/
theorem exists_lift_of_nsmul_eq_zero {d p k m n : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬ p ∣ m) (hn : n = p ^ k * m) (x : Fin d → ZMod n)
    (hx : (p ^ k : ℕ) • x = 0) :
    ∃! x' : Fin d → ZMod (p ^ k), x = m • remEmbed (p ^ k) n x' := by
  have hm_ne : m ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero p)
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hn_pos : 0 < n := hn ▸ mul_pos hpk_pos (Nat.pos_of_ne_zero hm_ne)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  have hcoord : ∀ i : Fin d, ∃ y : ZMod (p ^ k), x i = (m : ZMod n) * ((y.val : ℕ) : ZMod n) := by
    intro i
    have hxi : (p ^ k : ℕ) • x i = 0 := congrFun hx i
    have hxi_nat : ((p ^ k * (x i).val : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hxi]
    rw [ZMod.natCast_eq_zero_iff] at hxi_nat
    have hm_dvd : m ∣ (x i).val := (Nat.mul_dvd_mul_iff_left hpk_pos).mp (hn ▸ hxi_nat)
    rcases hm_dvd with ⟨q, hq⟩
    have hq_lt : q < p ^ k := by
      have hlt : (x i).val < n := ZMod.val_lt (x i)
      rw [hq, hn, mul_comm (p ^ k) m] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    refine ⟨(q : ZMod (p ^ k)), ?_⟩
    rw [ZMod.val_natCast_of_lt hq_lt, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]
  choose x' hx' using hcoord
  refine ⟨x', funext fun i ↦ ?_, fun y hy ↦ funext fun i ↦ ?_⟩
  · simp only [Pi.smul_apply, nsmul_eq_mul, remEmbed_apply, hx' i]
  · have hyi : x i = (m : ZMod n) * ((y i).val : ZMod n) := by
      simpa [Pi.smul_apply, nsmul_eq_mul, remEmbed_apply] using congrFun hy i
    have hmul_eq : (m : ZMod n) * ((y i).val : ZMod n) =
        (m : ZMod n) * ((x' i).val : ZMod n) := hyi.symm.trans (hx' i)
    have hdvd : (n : ℤ) ∣ (m : ℤ) * ((y i).val : ℤ) - (m : ℤ) * ((x' i).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hmul_eq
    rw [← mul_sub, hn, Nat.cast_mul, mul_comm ((p ^ k : ℕ) : ℤ) (m : ℤ)] at hdvd
    have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have hdvd_pk : ((p ^ k : ℕ) : ℤ) ∣ ((y i).val : ℤ) - ((x' i).val : ℤ) :=
      (mul_dvd_mul_iff_left hmZ).mp hdvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hdvd_pk
    exact sub_eq_zero.mp hdvd_pk

/-- Additive group homomorphism $\mathbb{Z}_{p^k}^d \to \mathbb{Z}_n^d$ given by
$y \mapsto m \cdot \mathrm{remEmbed}(y)$ when $n = p^k m$. -/
def mulRemHom {d p k m n : ℕ} [NeZero (p ^ k)] (hn : n = p ^ k * m) :
    (Fin d → ZMod (p ^ k)) →+ (Fin d → ZMod n) where
  toFun y := m • remEmbed (p ^ k) n y
  map_zero' := by
    ext i
    simp [remEmbed_apply]
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, remEmbed_apply]
    have hdvd_pk : ((p ^ k : ℕ) : ℤ) ∣
        (((x i).val : ℤ) + ((y i).val : ℤ)) - ((x i + y i).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, sub_self]
    rcases hdvd_pk with ⟨q, hq⟩
    have hdvd_n : (n : ℤ) ∣
        ((m : ℤ) * ((x i).val : ℤ) + (m : ℤ) * ((y i).val : ℤ)) -
          (m : ℤ) * ((x i + y i).val : ℤ) := by
      refine ⟨q, ?_⟩
      have hnZ : (n : ℤ) = ((p ^ k : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast hn
      calc ((m : ℤ) * ((x i).val : ℤ) + (m : ℤ) * ((y i).val : ℤ)) -
            (m : ℤ) * ((x i + y i).val : ℤ)
          = (m : ℤ) * ((((x i).val : ℤ) + ((y i).val : ℤ)) - ((x i + y i).val : ℤ)) := by ring
        _ = (m : ℤ) * (((p ^ k : ℕ) : ℤ) * q) := by rw [hq]
        _ = (n : ℤ) * q := by rw [hnZ]; ring
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd_n
    push_cast at hdvd_n
    exact (sub_eq_zero.mp hdvd_n).symm

/-- Injectivity of `mulRemHom` when $n = p^k m$ and $p \nmid m$. -/
theorem mulRemHom_injective {d p k m n : ℕ} (hp : Nat.Prime p) (hndvd : ¬ p ∣ m)
    (hn : n = p ^ k * m) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    Function.Injective (mulRemHom (d := d) hn) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h0 : (0 : Fin d → ZMod n) = m • remEmbed (p ^ k) n 0 := by
    ext i
    simp
  have hex := exists_lift_of_nsmul_eq_zero hp hndvd hn (0 : Fin d → ZMod n) (smul_zero _)
  exact hex.unique hy.symm h0

/-- Order preservation along $x' \mapsto m \cdot \mathrm{remEmbed}(x')$ when $n = p^k m$ and
$p \nmid m$. -/
theorem addOrderOf_mul_remEmbed {d p k m n : ℕ} (hp : Nat.Prime p) (hndvd : ¬ p ∣ m)
    (hn : n = p ^ k * m) (x' : Fin d → ZMod (p ^ k)) :
    addOrderOf (m • remEmbed (p ^ k) n x') = addOrderOf x' := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  exact addOrderOf_injective (mulRemHom (d := d) hn) (mulRemHom_injective hp hndvd hn) x'

/-- Existence and uniqueness of the nonzero lift $x' \in \mathbb{Z}_{p^k}^d$ satisfying
$x = m \cdot \mathrm{remEmbed}(x')$ when $x \in \mathbb{Z}_n^d$ has order $p^t$
($1 \le t \le k$). -/
theorem exists_lift_of_addOrderOf_eq_prime_pow {d p k m n t : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬ p ∣ m) (hn : n = p ^ k * m) (ht1 : 1 ≤ t) (htk : t ≤ k)
    {x : Fin d → ZMod n} (hord : addOrderOf x = p ^ t) :
    ∃! x' : Fin d → ZMod (p ^ k), x = m • remEmbed (p ^ k) n x' ∧ x' ≠ 0 := by
  have hpk_smul : (p ^ k : ℕ) • x = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord]
    exact Nat.pow_dvd_pow p htk
  obtain ⟨x', hx', huniq⟩ := exists_lift_of_nsmul_eq_zero hp hndvd hn x hpk_smul
  have hx'_ne : x' ≠ 0 := by
    rintro rfl
    have hx0 : x = 0 := by
      rw [hx']
      ext i
      simp
    rw [hx0, addOrderOf_zero] at hord
    have h1_lt : 1 < p ^ t := one_lt_pow₀ hp.one_lt (by omega)
    omega
  exact ⟨x', ⟨hx', hx'_ne⟩, fun y ⟨hy, _⟩ ↦ huniq y hy⟩

private lemma torusHat_multisetIndC_eq_sum {d N : ℕ} [NeZero N]
    (M : Multiset (Fin d → ZMod N)) (ξ : Fin d → ZMod N) :
    torusHat N (multisetIndC M) ξ = (M.map fun a ↦ piComplexAddChar N ξ a).sum := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp [torusHat_apply]
  | @cons a M ih =>
    have hadd : multisetIndC (a ::ₘ M) =
        multisetIndC M + fun x ↦ if x = a then (1 : ℂ) else 0 := by
      ext x; simp only [multisetIndC_apply, Multiset.count_cons, Pi.add_apply]
      split_ifs with h <;> simp [h]
    rw [hadd, torusHat_add, Pi.add_apply, ih, Multiset.map_cons, Multiset.sum_cons, torusHat_apply]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Algebraic projection identity (`LmProj`): when $n = p^k m$ with $p$ prime,
$p \nmid m$, and $x = m \cdot \mathrm{remEmbed}(x')$, we have
$\widehat{\mathbf{1}_A}(x) = \widehat{f}(x) = \widehat{g}(x')$. -/
theorem lmProj_of_eq {d p k m n : ℕ} (hp : Nat.Prime p) (hndvd : ¬ p ∣ m) (hn : n = p ^ k * m)
    (A : Multiset (Fin d → ZMod n))
    {x : Fin d → ZMod n} {x' : Fin d → ZMod (p ^ k)} (hx' : x = m • remEmbed (p ^ k) n x') :
    let hpk_dvd : p ^ k ∣ n := hn ▸ dvd_mul_right (p ^ k) m
    let A' : Multiset (Fin d → ZMod (p ^ k)) := A.map (projModDvd hpk_dvd)
    let f : (Fin d → ZMod n) → ℂ := multisetIndC (A'.map (remEmbed (p ^ k) n))
    let g : (Fin d → ZMod (p ^ k)) → ℂ := multisetIndC A'
    have : NeZero n :=
      ⟨hn ▸ mul_ne_zero (pow_ne_zero k hp.ne_zero) fun h ↦ hndvd (h ▸ dvd_zero p)⟩
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    torusHat n (multisetIndC A) x = torusHat n f x ∧
      torusHat n f x = torusHat (p ^ k) g x' := by
  intro hpk_dvd A' f g _ _
  have h1 : torusHat n (multisetIndC A) x = (A.map fun a ↦ piComplexAddChar n x a).sum :=
    torusHat_multisetIndC_eq_sum A x
  have h2 : torusHat n f x =
      (A.map fun a ↦ piComplexAddChar n x (remEmbed (p ^ k) n (projModDvd hpk_dvd a))).sum := by
    rw [torusHat_multisetIndC_eq_sum (A'.map (remEmbed (p ^ k) n)) x, Multiset.map_map,
      Multiset.map_map]
    rfl
  have h3 : torusHat (p ^ k) g x' =
      (A.map fun a ↦ piComplexAddChar (p ^ k) x' (projModDvd hpk_dvd a)).sum := by
    rw [torusHat_multisetIndC_eq_sum A' x', Multiset.map_map]
    rfl
  have hpt12 : ∀ a : Fin d → ZMod n,
      piComplexAddChar n x a =
        piComplexAddChar n x (remEmbed (p ^ k) n (projModDvd hpk_dvd a)) := by
    intro a
    rw [piComplexAddChar_apply, piComplexAddChar_apply, Circle.coe_inj,
      ZMod.piCircleAddChar_apply, ZMod.piCircleAddChar_apply, ZMod.injective_toCircle.eq_iff, hx']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, nsmul_eq_mul, remEmbed_apply, projModDvd_apply]
    have ha_div : (a i).val = p ^ k * ((a i).val / p ^ k) + (a i).val % p ^ k :=
      (Nat.div_add_mod (a i).val (p ^ k)).symm
    have hrem : (ZMod.castHom hpk_dvd (ZMod (p ^ k)) (a i)).val = (a i).val % p ^ k := by
      have hcast : ZMod.castHom hpk_dvd (ZMod (p ^ k)) (a i) = ((a i).val : ZMod (p ^ k)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (a i)]
        rw [map_natCast]
      rw [hcast, ZMod.val_natCast]
    rw [hrem]
    have ha_mod : a i = ((a i).val : ZMod n) := (ZMod.natCast_zmod_val (a i)).symm
    conv_lhs => rw [ha_mod, ha_div]
    push_cast
    have hkill : (m : ZMod n) * ((x' i).val : ZMod n) *
        ((p : ZMod n) ^ k * (((a i).val / p ^ k : ℕ) : ZMod n)) = 0 := by
      have hpk_mul : (m : ZMod n) * (p : ZMod n) ^ k = 0 := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, mul_comm, ← hn, ZMod.natCast_self]
      calc (m : ZMod n) * ((x' i).val : ZMod n) *
            ((p : ZMod n) ^ k * (((a i).val / p ^ k : ℕ) : ZMod n))
          = ((m : ZMod n) * (p : ZMod n) ^ k) *
              (((x' i).val : ZMod n) * (((a i).val / p ^ k : ℕ) : ZMod n)) := by ring
        _ = 0 := by rw [hpk_mul, zero_mul]
    rw [mul_add, hkill, zero_add]
  have hpt23 : ∀ a : Fin d → ZMod n,
      piComplexAddChar n x (remEmbed (p ^ k) n (projModDvd hpk_dvd a)) =
        piComplexAddChar (p ^ k) x' (projModDvd hpk_dvd a) := by
    intro a
    rw [piComplexAddChar_symm, piComplexAddChar_eq_exp,
      piComplexAddChar_symm, piComplexAddChar_eq_exp]
    have hm_ne : m ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero p)
    have hpk_le_n : p ^ k ≤ n := hn ▸ Nat.le_mul_of_pos_right (p ^ k) (Nat.pos_of_ne_zero hm_ne)
    have hrem_val : ∀ i : Fin d,
        (remEmbed (p ^ k) n (projModDvd hpk_dvd a) i).val = (projModDvd hpk_dvd a i).val :=
      fun i ↦ ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hpk_le_n)
    have hmod_sum : (n : ℤ) ∣
        ((∑ i : Fin d, (remEmbed (p ^ k) n (projModDvd hpk_dvd a) i).val * (x i).val : ℕ) : ℤ) -
          (m : ℤ) * ((∑ i : Fin d, (projModDvd hpk_dvd a i).val * (x' i).val : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [Finset.mul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx_i := congrFun hx' i
      simp only [Pi.smul_apply, nsmul_eq_mul, remEmbed_apply] at hx_i
      rw [hrem_val i, ZMod.natCast_zmod_val, hx_i]
      ring
    rcases hmod_sum with ⟨q, hq⟩
    have hnC : (n : ℂ) = ((p ^ k : ℕ) : ℂ) * (m : ℂ) := by exact_mod_cast hn
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have hpkC : ((p ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
    have hsumC :
        ((∑ i : Fin d,
            (remEmbed (p ^ k) n (projModDvd hpk_dvd a) i).val * (x i).val : ℕ) : ℂ) =
          (m : ℂ) * ((∑ i : Fin d, (projModDvd hpk_dvd a i).val * (x' i).val : ℕ) : ℂ) +
            (n : ℂ) * (q : ℂ) := by
      have hqZ :
          ((∑ i : Fin d,
              (remEmbed (p ^ k) n (projModDvd hpk_dvd a) i).val * (x i).val : ℕ) : ℤ) =
            (m : ℤ) * ((∑ i : Fin d, (projModDvd hpk_dvd a i).val * (x' i).val : ℕ) : ℤ) +
              (n : ℤ) * q := by linarith
      exact_mod_cast hqZ
    have harg :
        2 * Real.pi * Complex.I *
            ((∑ i : Fin d,
              (remEmbed (p ^ k) n (projModDvd hpk_dvd a) i).val * (x i).val : ℕ) : ℂ) /
            (n : ℂ) =
          2 * Real.pi * Complex.I *
              ((∑ i : Fin d, (projModDvd hpk_dvd a i).val * (x' i).val : ℕ) : ℂ) /
              ((p ^ k : ℕ) : ℂ) +
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hsumC, hnC]
      field_simp
    have hexp1 : Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨q, rfl⟩
    rw [harg, Complex.exp_add, hexp1, mul_one]
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    congr 1
    exact Multiset.map_congr rfl fun a _ ↦ hpt12 a
  · rw [h2, h3]
    congr 1
    exact Multiset.map_congr rfl fun a _ ↦ hpt23 a

/-- Prime-power projection of discrete torus Fourier transforms (`LmProj`): let $n = p^k m$ with
$p$ prime and $p \nmid m$, and set $A' = \pi_{p^k}(A)$. Let $f$ and $g$ be the characteristic
functions of $A'$ on $\mathbb{Z}_n^d$ (via remainder representatives in
$\{0, \ldots, p^k - 1\}^d$) and $\mathbb{Z}_{p^k}^d$, respectively. If $x \in \mathbb{Z}_n^d$ has
order $p^t$ for some $1 \le t \le k$, then there exists a unique $x' \in \mathbb{Z}_{p^k}^d$
satisfying $x = m x'$, and we have $\widehat{\mathbf{1}_A}(x) = \widehat{f}(x) =
  \widehat{g}(x')$. -/
theorem lmProj {d p k m n : ℕ} (hp : Nat.Prime p) (hndvd : ¬ p ∣ m) (hn : n = p ^ k * m)
    (A : Multiset (Fin d → ZMod n))
    {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k)
    {x : Fin d → ZMod n} (hord : addOrderOf x = p ^ t) :
    let hpk_dvd : p ^ k ∣ n := hn ▸ dvd_mul_right (p ^ k) m
    let A' : Multiset (Fin d → ZMod (p ^ k)) := A.map (projModDvd hpk_dvd)
    let f : (Fin d → ZMod n) → ℂ := multisetIndC (A'.map (remEmbed (p ^ k) n))
    let g : (Fin d → ZMod (p ^ k)) → ℂ := multisetIndC A'
    have : NeZero n :=
      ⟨hn ▸ mul_ne_zero (pow_ne_zero k hp.ne_zero) fun h ↦ hndvd (h ▸ dvd_zero p)⟩
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ∃! x' : Fin d → ZMod (p ^ k), x = m • remEmbed (p ^ k) n x' ∧
      torusHat n (multisetIndC A) x = torusHat n f x ∧
      torusHat n f x = torusHat (p ^ k) g x' := by
  obtain ⟨x', ⟨hx', _⟩, huniq⟩ :=
    exists_lift_of_addOrderOf_eq_prime_pow hp hndvd hn ht1 htk hord
  obtain ⟨h12, h23⟩ := lmProj_of_eq hp hndvd hn A hx'
  refine ⟨x', ⟨hx', h12, h23⟩, fun y ⟨hy, _⟩ ↦ ?_⟩
  have hy_ne : y ≠ 0 := by
    rintro rfl
    have hx0 : x = 0 := by
      rw [hy]
      ext i
      simp
    rw [hx0, addOrderOf_zero] at hord
    have h1_lt : 1 < p ^ t := one_lt_pow₀ hp.one_lt (by omega)
    omega
  exact huniq y ⟨hy, hy_ne⟩

/-- Finset corollary of prime-power projection (`LmProj`): for a finite subset
$A \subseteq \mathbb{Z}_n^d$ with $n = p^k m$ ($p$ prime, $p \nmid m$), $A' = \pi_{p^k}(A)$, and
$x \in \mathbb{Z}_n^d$ of order $p^t$ ($1 \le t \le k$), there exists a unique
$x' \in \mathbb{Z}_{p^k}^d$ satisfying $x = m x'$ and
$\widehat{\mathbf{1}_A}(x) = \widehat{f}(x) = \widehat{g}(x')$. -/
theorem lmProj_finset {d p k m n : ℕ} (hp : Nat.Prime p) (hndvd : ¬ p ∣ m) (hn : n = p ^ k * m)
    [DecidableEq (Fin d → ZMod n)] (A : Finset (Fin d → ZMod n))
    {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k)
    {x : Fin d → ZMod n} (hord : addOrderOf x = p ^ t) :
    let hpk_dvd : p ^ k ∣ n := hn ▸ dvd_mul_right (p ^ k) m
    let A' : Multiset (Fin d → ZMod (p ^ k)) := A.val.map (projModDvd hpk_dvd)
    let f := multisetIndC (A'.map (remEmbed (p ^ k) n))
    let g := multisetIndC A'
    have : NeZero n :=
      ⟨hn ▸ mul_ne_zero (pow_ne_zero k hp.ne_zero) fun h ↦ hndvd (h ▸ dvd_zero p)⟩
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ∃! x' : Fin d → ZMod (p ^ k), x = m • remEmbed (p ^ k) n x' ∧
      torusHat n (setIndC A) x = torusHat n f x ∧
      torusHat n f x = torusHat (p ^ k) g x' := by
  intro hpk_dvd A' f g _ _
  simp_rw [setIndC_eq_multisetIndC A]
  exact lmProj hp hndvd hn A.val ht1 htk hord

end Lemma3

/-! ### Lemma 4 (`LmEquiv`): Cyclic-Generator Equivalence Classes and Zero Sets -/

section Lemma4

/-- Equivalence relation $g \sim g'$ on an additive group when $g$ and $g'$ generate the same
cyclic subgroup. -/
def cyclicGenRel {G : Type*} [AddCommGroup G] (g g' : G) : Prop :=
  AddSubgroup.closure ({g} : Set G) = AddSubgroup.closure ({g'} : Set G)

/-- Definitional equation for `cyclicGenRel`. -/
theorem cyclicGenRel_def {G : Type*} [AddCommGroup G] (g g' : G) :
    cyclicGenRel g g' ↔
      AddSubgroup.closure ({g} : Set G) = AddSubgroup.closure ({g'} : Set G) := Iff.rfl

/-- `cyclicGenRel` as a `Setoid` on an additive commutative group. -/
def cyclicGenSetoid (G : Type*) [AddCommGroup G] : Setoid G where
  r := cyclicGenRel
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Predicate expressing that $E \subseteq G$ is an equivalence class under `cyclicGenRel`. -/
def IsCyclicEquivClass {G : Type*} [AddCommGroup G] (E : Set G) : Prop :=
  ∃ g : G, E = {g' | cyclicGenRel g g'}

/-- Definitional equation for `IsCyclicEquivClass`. -/
theorem isCyclicEquivClass_def {G : Type*} [AddCommGroup G] (E : Set G) :
    IsCyclicEquivClass E ↔ ∃ g : G, E = {g' | cyclicGenRel g g'} := Iff.rfl

/-- Order $\mathrm{ord}(E)$ of a cyclic-generator equivalence class $E$. -/
noncomputable def cyclicClassOrder {G : Type*} [AddCommGroup G] (E : Set G) : ℕ := by
  classical
  exact if h : ∃ g : G, g ∈ E then addOrderOf h.choose else 0

/-- Elements related by `cyclicGenRel` have equal additive order. -/
theorem addOrderOf_eq_of_cyclicGenRel {G : Type*} [AddCommGroup G] {g g' : G}
    (h : cyclicGenRel g g') : addOrderOf g = addOrderOf g' := by
  have hz : AddSubgroup.zmultiples g = AddSubgroup.zmultiples g' := by
    rw [AddSubgroup.zmultiples_eq_closure, AddSubgroup.zmultiples_eq_closure]
    exact h
  rw [← Nat.card_zmultiples g, ← Nat.card_zmultiples g', hz]

/-- Every element $g \in E$ has additive order equal to `cyclicClassOrder E`. -/
theorem cyclicClassOrder_eq {G : Type*} [AddCommGroup G] {E : Set G}
    (hE : IsCyclicEquivClass E) {g : G} (hg : g ∈ E) :
    cyclicClassOrder E = addOrderOf g := by
  classical
  have hex : ∃ x : G, x ∈ E := ⟨g, hg⟩
  simp only [cyclicClassOrder, hex, ↓reduceDIte]
  rcases hE with ⟨g₀, rfl⟩
  have h1 : cyclicGenRel g₀ hex.choose := hex.choose_spec
  have h2 : cyclicGenRel g₀ g := hg
  exact addOrderOf_eq_of_cyclicGenRel (h1.symm.trans h2)

/-- Characterization of `cyclicGenRel g g'` in a finite additive group: $g \sim g'$ iff
$g' = k \cdot g$ for some $k \in \mathbb{N}$ coprime to $\mathrm{addOrderOf}(g)$. -/
theorem cyclicGenRel_iff_exists_coprime_nsmul {G : Type*} [AddCommGroup G] [Finite G]
    (g g' : G) :
    cyclicGenRel g g' ↔ ∃ k : ℕ, Nat.Coprime k (addOrderOf g) ∧ g' = k • g := by
  set m := addOrderOf g
  have hm_pos : 0 < m := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite g)
  constructor
  · intro h
    have hg'_mem : g' ∈ AddSubgroup.zmultiples g := by
      rw [AddSubgroup.zmultiples_eq_closure, h]
      exact AddSubgroup.subset_closure (Set.mem_singleton g')
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg'_mem
    let k : ℕ := (z % (m : ℤ)).toNat
    have hk_eq : (k : ℤ) • g = z • g := by
      have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hkZ : (k : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hmZ)
      have hmod : z = (m : ℤ) * (z / (m : ℤ)) + (k : ℤ) := by
        rw [hkZ]
        exact (Int.mul_ediv_add_emod z (m : ℤ)).symm
      have hcomm : m • ((z / (m : ℤ)) • g) = (z / (m : ℤ)) • (m • g) :=
        smul_comm m (z / (m : ℤ)) g
      conv_rhs =>
        rw [hmod, add_smul, mul_smul, natCast_zsmul, hcomm, addOrderOf_nsmul_eq_zero,
          smul_zero, zero_add]
    have hkg_eq : k • g = z • g := by
      rw [← natCast_zsmul]
      exact hk_eq
    have hg_mem : g ∈ AddSubgroup.zmultiples (z • g) := by
      rw [AddSubgroup.zmultiples_eq_closure, ← h]
      exact AddSubgroup.subset_closure (Set.mem_singleton g)
    obtain ⟨w, hw⟩ := AddSubgroup.mem_zmultiples_iff.mp hg_mem
    let l : ℕ := (w % (m : ℤ)).toNat
    have hl_eq : l • (k • g) = g := by
      have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hlZ : (l : ℤ) = w % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg w hmZ)
      have hmod : w = (m : ℤ) * (w / (m : ℤ)) + (l : ℤ) := by
        rw [hlZ]
        exact (Int.mul_ediv_add_emod w (m : ℤ)).symm
      calc l • (k • g) = (l : ℤ) • (z • g) := by rw [hkg_eq, natCast_zsmul]
        _ = (w - (m : ℤ) * (w / (m : ℤ))) • (z • g) := by
          congr 1; linarith
        _ = w • (z • g) - ((w / (m : ℤ)) • ((m : ℤ) • (z • g))) := by
          rw [sub_smul]
          congr 1
          rw [mul_comm, mul_smul]
        _ = g := by
          have hmzg : (m : ℤ) • (z • g) = 0 := by
            rw [smul_comm, natCast_zsmul, addOrderOf_nsmul_eq_zero, smul_zero]
          rw [hw, hmzg, smul_zero, sub_zero]
    rw [← mul_smul] at hl_eq
    have hmul_sub : (l * k - 1) • g = 0 := by
      by_cases hlk : 1 ≤ l * k
      · rw [sub_nsmul g hlk, hl_eq, one_smul]
        abel
      · have hlk0 : l * k = 0 := by omega
        rw [hlk0, zero_smul] at hl_eq
        simp [hl_eq.symm]
    have hdvd : m ∣ l * k - 1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmul_sub
    have hcop : Nat.Coprime k m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      have hdvd_lk : Nat.gcd k m ∣ l * k := dvd_mul_of_dvd_right (Nat.gcd_dvd_left k m) l
      have hdvd_sub : Nat.gcd k m ∣ l * k - 1 := (Nat.gcd_dvd_right k m).trans hdvd
      have hdvd_1 : Nat.gcd k m ∣ 1 := by
        have h1_eq : 1 = l * k - (l * k - 1) := by
          by_cases hlk : 1 ≤ l * k
          · omega
          · have hlk0 : l * k = 0 := by omega
            rw [hlk0, zero_smul] at hl_eq
            exfalso
            have hm1 : m = 1 := Nat.eq_one_of_dvd_one
              (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simp [hl_eq.symm]))
            rw [hm1] at hne
            exact hne (Nat.gcd_one_right k)
        rw [h1_eq]
        exact Nat.dvd_sub hdvd_lk hdvd_sub
      exact hne (Nat.dvd_one.mp hdvd_1)
    exact ⟨k, hcop, hkg_eq.symm⟩
  · rintro ⟨k, hcop, rfl⟩
    rw [cyclicGenRel_def, ← AddSubgroup.zmultiples_eq_closure,
      ← AddSubgroup.zmultiples_eq_closure]
    refine le_antisymm ?_ ?_
    · rw [AddSubgroup.zmultiples_le]
      have huv := Nat.gcd_eq_gcd_ab k m
      rw [hcop.gcd_eq_one, Nat.cast_one] at huv
      have hg_eq : g = (Nat.gcdA k m) • (k • g) := by
        calc g = (1 : ℤ) • g := (one_smul ℤ g).symm
          _ = ((k : ℤ) * Nat.gcdA k m + (m : ℤ) * Nat.gcdB k m) • g := by rw [← huv]
          _ = (Nat.gcdA k m) • (k • g) + (Nat.gcdB k m) • (m • g) := by
            rw [add_smul, mul_comm (k : ℤ) _, mul_smul, natCast_zsmul,
              mul_comm (m : ℤ) _, mul_smul, natCast_zsmul]
          _ = (Nat.gcdA k m) • (k • g) := by rw [addOrderOf_nsmul_eq_zero, smul_zero, add_zero]
      have hmem : (Nat.gcdA k m) • (k • g) ∈ AddSubgroup.zmultiples (k • g) :=
        AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples (k • g)) (Nat.gcdA k m)
      rwa [← hg_eq] at hmem
    · rw [AddSubgroup.zmultiples_le]
      rw [← natCast_zsmul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples g) (k : ℤ)

private lemma piComplexAddChar_nsmul_left (n : ℕ) [NeZero n] {d : ℕ} (k : ℕ)
    (x a : Fin d → ZMod n) :
    piComplexAddChar n (k • x) a = (piComplexAddChar n x a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_nsmul, one_nsmul, piComplexAddChar_add_left, AddChar.add_apply, ih, pow_succ]

/-- Multiset cyclic-equivalence invariance (`LmEquiv`): if $E$ is a cyclic-generator
equivalence class in $\mathbb{Z}_n^d$ and $\widehat{\mathbf{1}_M}(x) = 0$ for some $x \in E$,
then $\widehat{\mathbf{1}_M}(y) = 0$ for all $y \in E$. -/
theorem lmEquiv_multiset {d n : ℕ} [NeZero n] (E : Set (Fin d → ZMod n))
    (hE : IsCyclicEquivClass E) (M : Multiset (Fin d → ZMod n))
    {x y : Fin d → ZMod n} (hx : x ∈ E) (hy : y ∈ E)
    (hzero : torusHat n (multisetIndC M) x = 0) :
    torusHat n (multisetIndC M) y = 0 := by
  classical
  have hrel : cyclicGenRel x y := by
    rcases hE with ⟨g, rfl⟩
    exact Eq.trans hx.symm hy
  obtain ⟨k, hcop, rfl⟩ := (cyclicGenRel_iff_exists_coprime_nsmul x y).mp hrel
  set m := addOrderOf x
  have hm_pos : 0 < m := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x)
  have : NeZero m := ⟨hm_pos.ne'⟩
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm_pos.ne'
  have hpow1 : ∀ a : Fin d → ZMod n, (piComplexAddChar n x a) ^ m = 1 := by
    intro a
    rw [← piComplexAddChar_nsmul_left n m x a, addOrderOf_nsmul_eq_zero,
      piComplexAddChar_zero_left, AddChar.zero_apply]
  have hex_c : ∀ a : Fin d → ZMod n, ∃ c : ℕ, piComplexAddChar n x a = ω ^ c := by
    intro a
    obtain ⟨c, _, hc⟩ := hω.eq_pow_of_pow_eq_one (hpow1 a)
    exact ⟨c, hc.symm⟩
  choose c hc using hex_c
  let P : Polynomial ℚ := (M.map fun a ↦ Polynomial.X ^ c a).sum
  have haeval_ω : Polynomial.aeval ω P = 0 := by
    have hmap : Polynomial.aeval ω P = (M.map fun a ↦ ω ^ c a).sum := by
      simp only [P, map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow,
        Polynomial.aeval_X]
    rw [hmap]
    have hcongr : (M.map fun a ↦ ω ^ c a) = M.map fun a ↦ piComplexAddChar n x a :=
      Multiset.map_congr rfl fun a _ ↦ (hc a).symm
    rw [hcongr, ← torusHat_multisetIndC_eq_sum]
    exact hzero
  have hcyc_ω : Polynomial.aeval ω (Polynomial.cyclotomic m ℚ) = 0 := by
    have hroot : Polynomial.IsRoot (Polynomial.cyclotomic m ℂ) ω :=
      hω.isRoot_cyclotomic hm_pos
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hroot
  have hmin : minpoly ℚ ω = Polynomial.cyclotomic m ℚ :=
    (minpoly.eq_of_irreducible_of_monic
      (Polynomial.cyclotomic.irreducible_rat hm_pos)
      hcyc_ω
      (Polynomial.cyclotomic.monic m ℚ)).symm
  have hdvd : Polynomial.cyclotomic m ℚ ∣ P := by
    rw [← hmin]
    exact minpoly.dvd ℚ ω haeval_ω
  have hωk : IsPrimitiveRoot (ω ^ k) m := hω.pow_of_coprime k hcop
  have hcyc_zero : Polynomial.aeval (ω ^ k) (Polynomial.cyclotomic m ℚ) = 0 := by
    have hroot : Polynomial.IsRoot (Polynomial.cyclotomic m ℂ) (ω ^ k) :=
      hωk.isRoot_cyclotomic hm_pos
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hroot
  have haeval_ωk : Polynomial.aeval (ω ^ k) P = 0 := by
    rcases hdvd with ⟨Q, hQ⟩
    rw [hQ, map_mul, hcyc_zero, zero_mul]
  have hmap_k : Polynomial.aeval (ω ^ k) P = (M.map fun a ↦ (ω ^ k) ^ c a).sum := by
    simp only [P, map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow,
      Polynomial.aeval_X]
  rw [hmap_k] at haeval_ωk
  have hcongr : (M.map fun a ↦ (ω ^ k) ^ c a) =
      M.map fun a ↦ piComplexAddChar n (k • x) a := by
    refine Multiset.map_congr rfl fun a _ ↦ ?_
    have hpowk : piComplexAddChar n (k • x) a = (piComplexAddChar n x a) ^ k :=
      piComplexAddChar_nsmul_left n k x a
    rw [hpowk, hc a, pow_right_comm]
  rw [hcongr, ← torusHat_multisetIndC_eq_sum] at haeval_ωk
  exact haeval_ωk

/-- Cyclic-equivalence invariance (`LmEquiv`): let $E$ be an equivalence class under $\sim$ in
$\mathbb{Z}_n^d$ and $A \subseteq \mathbb{Z}_n^d$. If $A$ annihilates one element of $E$, then
it annihilates the entire equivalence class $E$. -/
theorem lmEquiv {d n : ℕ} [NeZero n] [DecidableEq (Fin d → ZMod n)]
    (E : Set (Fin d → ZMod n)) (hE : IsCyclicEquivClass E)
    (A : Finset (Fin d → ZMod n)) {x y : Fin d → ZMod n} (hx : x ∈ E) (hy : y ∈ E)
    (hzero : torusHat n (setIndC A) x = 0) :
    torusHat n (setIndC A) y = 0 := by
  rw [setIndC_eq_multisetIndC] at hzero ⊢
  exact lmEquiv_multiset E hE A.val hx hy hzero

end Lemma4

/-! ### Lemma 5 (`LmDerived`): Derived Sets of Smallest-Prime-Divisor Order -/

section Lemma5

/-- A finite subset $E' \subseteq G$ is a *derived set* of $E \subseteq G$ if
$E' \subseteq E \cup \{0\}$ and $\Delta E' \subseteq E$. -/
def IsDerivedSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    (E : Set G) (E' : Finset G) : Prop :=
  (E' : Set G) ⊆ E ∪ ({0} : Set G) ∧ (diffSet E' : Set G) ⊆ E

/-- Definitional equation for `IsDerivedSet`. -/
theorem isDerivedSet_def {G : Type*} [AddCommGroup G] [DecidableEq G]
    (E : Set G) (E' : Finset G) :
    IsDerivedSet E E' ↔ (E' : Set G) ⊆ E ∪ ({0} : Set G) ∧ (diffSet E' : Set G) ⊆ E := Iff.rfl

/-- Existence of prime-divisor derived sets (`LmDerived`): let $E$ be an equivalence class under
$\sim$ in a finite Abelian group $G$. If $p$ is the smallest prime divisor of $\mathrm{ord}(E)$,
then $E$ admits a derived set $E'$ of size $p$. -/
theorem lmDerived {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (E : Set G) (hE : IsCyclicEquivClass E) {p : ℕ} (hp : Nat.Prime p)
    (hdvd : p ∣ cyclicClassOrder E)
    (hmin : ∀ q : ℕ, Nat.Prime q → q ∣ cyclicClassOrder E → p ≤ q) :
    ∃ E' : Finset G, E'.card = p ∧ IsDerivedSet E E' := by
  let : Fintype G := Fintype.ofFinite G
  rcases hE with ⟨h, rfl⟩
  have hh_mem : h ∈ {g' : G | cyclicGenRel h g'} := rfl
  have hord_eq : cyclicClassOrder {g' : G | cyclicGenRel h g'} = addOrderOf h :=
    cyclicClassOrder_eq ⟨h, rfl⟩ hh_mem
  rw [hord_eq] at hdvd hmin
  set m := addOrderOf h
  have hm_pos : 0 < m :=
    lt_of_lt_of_le hp.pos
      (Nat.le_of_dvd (addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite h)) hdvd)
  have hp_le_m : p ≤ m := Nat.le_of_dvd hm_pos hdvd
  have hcop_lt : ∀ k : ℕ, 0 < k → k < p → Nat.Coprime k m := by
    intro k hk0 hkp
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set q := (Nat.gcd k m).minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime hne
    have hq_dvd_gcd : q ∣ Nat.gcd k m := Nat.minFac_dvd (Nat.gcd k m)
    have hq_dvd_k : q ∣ k := hq_dvd_gcd.trans (Nat.gcd_dvd_left k m)
    have hq_dvd_m : q ∣ m := hq_dvd_gcd.trans (Nat.gcd_dvd_right k m)
    have hq_le_k : q ≤ k := Nat.le_of_dvd hk0 hq_dvd_k
    have hp_le_q : p ≤ q := hmin q hq_prime hq_dvd_m
    omega
  let E' : Finset G := (Finset.range p).image fun k ↦ k • h
  have hinj : Set.InjOn (fun k : ℕ ↦ k • h) (Finset.range p : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : (k₂ - k₁) • h = 0 := by
        dsimp only at heq
        rw [sub_nsmul h hlt.le, heq]
        abel
      have hdvd_sub : m ∣ k₂ - k₁ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub
      have hle_sub : m ≤ k₂ - k₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd_sub
      omega
    · have hsub : (k₁ - k₂) • h = 0 := by
        dsimp only at heq
        rw [sub_nsmul h hlt.le, heq]
        abel
      have hdvd_sub : m ∣ k₁ - k₂ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub
      have hle_sub : m ≤ k₁ - k₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd_sub
      omega
  refine ⟨E', ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [zero_smul]
      exact Or.inr (Set.mem_singleton 0)
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      exact Or.inl ((cyclicGenRel_iff_exists_coprime_nsmul h (k • h)).mpr
        ⟨k, hcop_lt k hk_pos hk, rfl⟩)
  · intro z hz
    rw [Finset.mem_coe, mem_diffSet_iff] at hz
    rcases hz with ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
    rw [Finset.mem_image] at hs₁ hs₂
    rcases hs₁ with ⟨k₁, hk₁, rfl⟩
    rcases hs₂ with ⟨k₂, hk₂, rfl⟩
    rw [Finset.mem_range] at hk₁ hk₂
    have hkne : k₁ ≠ k₂ := fun heq ↦ hne (congrArg (fun t : ℕ ↦ t • h) heq)
    rcases lt_or_gt_of_ne hkne with hlt | hlt
    · have hdiff_lt : k₂ - k₁ < p := by omega
      have hdiff_pos : 0 < k₂ - k₁ := Nat.sub_pos_of_lt hlt
      have hcop_diff : Nat.Coprime (k₂ - k₁) m := hcop_lt (k₂ - k₁) hdiff_pos hdiff_lt
      let r : ℕ := m - (k₂ - k₁)
      have hr_smul : r • h = k₁ • h - k₂ • h := by
        have hle : k₂ - k₁ ≤ m := hdiff_lt.le.trans hp_le_m
        rw [sub_nsmul h hle, addOrderOf_nsmul_eq_zero, sub_nsmul h hlt.le]
        abel
      have hcop_r : Nat.Coprime r m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hle : k₂ - k₁ ≤ m := hdiff_lt.le.trans hp_le_m
        have hle' : m - (k₂ - k₁) ≤ m := Nat.sub_le m (k₂ - k₁)
        calc Nat.gcd (m - (k₂ - k₁)) m
            = Nat.gcd (m - (k₂ - k₁)) (m - (m - (k₂ - k₁))) :=
              (Nat.gcd_sub_self_right hle').symm
          _ = Nat.gcd (m - (k₂ - k₁)) (k₂ - k₁) := by rw [Nat.sub_sub_self hle]
          _ = Nat.gcd m (k₂ - k₁) := Nat.gcd_sub_self_left hle
          _ = Nat.gcd (k₂ - k₁) m := Nat.gcd_comm m (k₂ - k₁)
          _ = 1 := hcop_diff.gcd_eq_one
      exact (cyclicGenRel_iff_exists_coprime_nsmul h (k₁ • h - k₂ • h)).mpr
        ⟨r, hcop_r, hr_smul.symm⟩
    · have hdiff_lt : k₁ - k₂ < p := by omega
      have hdiff_pos : 0 < k₁ - k₂ := Nat.sub_pos_of_lt hlt
      have hcop_diff : Nat.Coprime (k₁ - k₂) m := hcop_lt (k₁ - k₂) hdiff_pos hdiff_lt
      have hr_smul : (k₁ - k₂) • h = k₁ • h - k₂ • h := by
        rw [sub_nsmul h hlt.le, sub_eq_add_neg]
      exact (cyclicGenRel_iff_exists_coprime_nsmul h (k₁ • h - k₂ • h)).mpr
        ⟨k₁ - k₂, hcop_diff, hr_smul.symm⟩

end Lemma5

end Papers.arxiv_2509_23752
