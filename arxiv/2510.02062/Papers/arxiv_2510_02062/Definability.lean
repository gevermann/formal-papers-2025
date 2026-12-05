module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Kamiński, "Definable sets in
   Skolem arithmetic", arXiv:2510.02062 (v1), https://arxiv.org/abs/2510.02062v1. Original paper
   copyright (c) 2025 Łukasz Kamiński, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Definability
public import Papers.arxiv_2510_02062.Basic

/-!
# Parameter-Free Definability of Semiskolemian Sets

Formalizes the easier (reverse) implication of the main characterization theorem in Łukasz
Kamiński's *Definable sets in Skolem arithmetic* (`arXiv:2510.02062v1`, `skolem.tex`,
lines 190–200): every skolemian set and every semiskolemian set $S \subseteq (\mathbb{N}_+)^d$ is
parameter-free definable (`(∅ : Set ℕ+).Definable mulLanguage S`) in Skolem arithmetic
$\langle \mathbb{N}_+; \cdot, = \rangle$.

Starting from multiplication in `mulLanguage`, we establish parameter-free definability of the
multiplicative identity $1$, divisibility, primality, prime powers, and $p$-primary parts
$p^{V_p(w)}$, lift linear and semilinear Presburger constraints on valuation vectors
$V_p(\mathbf{w})$ via prime-power witnesses, and conclude parameter-free definability of
`skolemDef`, `IsSkolemian`, and `IsSemiskolemian`.

## Main declarations

- `definableFun_mul`, `definableFun_one`, `definableFun_pow`, `definableFun_pow_mul`,
  `definableFun_finset_prod`: closure of parameter-free `Set.DefinableFun` in `mulLanguage` on `ℕ+`
  under multiplication, constant `1`, natural powers, and finite products.
- `definable_eq_one`, `definable_dvd`, `pnat_prime_iff`, `definable_prime`,
  `prime_and_exists_pow_iff`, `definable_isPrimePow`, `primaryPart_iff`, `definable_primaryPart`:
  parameter-free definability of core multiplicative arithmetic predicates on `ℕ+`.
- `IsLinearSet.definable_valVec`, `IsSemilinearSet.definable_valVec`: parameter-free definability
  of linear and semilinear constraints on prime valuation vectors $V_p(\mathbf{w})$.
- `definable_skolemDef`, `definable_skolemDefZero`, `IsSkolemian.definable`,
  `IsSemiskolemian.definable`: parameter-free definability of skolemian and semiskolemian sets in
  Skolem arithmetic.

## Source correspondence

Corresponds to `skolem.tex` (`arXiv:2510.02062v1`):
- Definable sets (`\label{thm:main}`, reverse implication, lines 190–200):
  `definable_eq_one`, `definable_dvd`, `definable_prime`, `definable_isPrimePow`,
  `definable_primaryPart`, `definableFun_pow_mul`, `IsLinearSet.definable_valVec`,
  `IsSemilinearSet.definable_valVec`, `definable_skolemDef`, `IsSkolemian.definable`,
  `IsSemiskolemian.definable`.

## Formalization Notes

- In `skolem.tex` (lines 198–199), the author omits the proof that every semiskolemian set is
  definable in Skolem arithmetic. This module provides a complete parameter-free proof over
  `mulLanguage` on `ℕ+`.
-/

public section

namespace Papers.arxiv_2510_02062

open FirstOrder Matrix

/-! ## Section 1: Definable Functions and Logical Combinators in `mulLanguage` -/

section DefinableCombinators

private lemma dvar {α : Type*} (i : α) :
    (∅ : Set ℕ+).DefinableFun mulLanguage (fun v : α → ℕ+ ↦ v i) :=
  mulLanguage.definableFun_var i

private lemma pnat_mul_self_eq_self (x : ℕ+) : x * x = x ↔ x = 1 := by
  rw [← PNat.coe_inj, PNat.mul_coe, ← PNat.coe_eq_one_iff]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left x.pos (h.trans (Nat.mul_one _).symm),
    fun h ↦ by rw [h]⟩

/-- Pointwise multiplication of two parameter-free definable functions on `ℕ+` in `mulLanguage` is
parameter-free definable. -/
theorem definableFun_mul {α : Type*} {f g : (α → ℕ+) → ℕ+}
    (hf : (∅ : Set ℕ+).DefinableFun mulLanguage f)
    (hg : (∅ : Set ℕ+).DefinableFun mulLanguage g) :
    (∅ : Set ℕ+).DefinableFun mulLanguage (fun v ↦ f v * g v) := by
  have hmul : (∅ : Set ℕ+).DefinableFun mulLanguage (fun u : Fin 2 → ℕ+ ↦ u 0 * u 1) := by
    convert Set.DefinableFun.fun_symbol (M := ℕ+) mulLanguageOp using 1
    ext u; exact (mulLanguage_funMap_two u).symm
  have hpair : (∅ : Set ℕ+).DefinableMap mulLanguage (fun v : α → ℕ+ ↦ ![f v, g v]) :=
    fun i ↦ Fin.cases hf (fun j ↦ Fin.cases hg (fun k ↦ k.elim0) j) i
  exact hmul.comp hpair

/-- The constant function `1 : ℕ+` is parameter-free definable in `mulLanguage`, since on `ℕ+` the
unique idempotent satisfying $y \cdot y = y$ is $y = 1$. -/
theorem definableFun_one {α : Type*} :
    (∅ : Set ℕ+).DefinableFun mulLanguage (fun _ : α → ℕ+ ↦ (1 : ℕ+)) := by
  have hv := dvar (none : Option α)
  have hgraph :
      (∅ : Set ℕ+).Definable mulLanguage ((fun _ : α → ℕ+ ↦ (1 : ℕ+)).tupleGraph) := by
    convert (definableFun_mul hv hv).ofPred_eq hv using 1
    ext w; simp only [Function.tupleGraph, Set.mem_ofPred_eq]
    exact eq_comm.trans (pnat_mul_self_eq_self (w none)).symm
  exact Set.empty_definableFun_iff.mpr (Set.empty_definable_iff.mp hgraph)

/-- Raising a parameter-free definable function on `ℕ+` to a fixed natural exponent
$e \in \mathbb{N}$ is parameter-free definable in `mulLanguage`. -/
theorem definableFun_pow {α : Type*} {f : (α → ℕ+) → ℕ+}
    (hf : (∅ : Set ℕ+).DefinableFun mulLanguage f) (e : ℕ) :
    (∅ : Set ℕ+).DefinableFun mulLanguage (fun v ↦ f v ^ e) := by
  induction e with
  | zero => simpa only [pow_zero] using definableFun_one
  | succ e ih => simpa only [pow_succ] using definableFun_mul ih hf

/-- Multiplying a parameter-free definable function $g$ by a fixed natural power $f^e$ is
parameter-free definable in `mulLanguage`. -/
theorem definableFun_pow_mul {α : Type*} {f g : (α → ℕ+) → ℕ+}
    (hf : (∅ : Set ℕ+).DefinableFun mulLanguage f)
    (hg : (∅ : Set ℕ+).DefinableFun mulLanguage g) (e : ℕ) :
    (∅ : Set ℕ+).DefinableFun mulLanguage (fun v ↦ g v * f v ^ e) :=
  definableFun_mul hg (definableFun_pow hf e)

/-- A `Finset`-indexed product of parameter-free definable functions on `ℕ+` is parameter-free
definable in `mulLanguage`. -/
theorem definableFun_finset_prod {α ι : Type*} (s : Finset ι) {f : ι → (α → ℕ+) → ℕ+}
    (hf : ∀ i ∈ s, (∅ : Set ℕ+).DefinableFun mulLanguage (f i)) :
    (∅ : Set ℕ+).DefinableFun mulLanguage (fun v ↦ ∏ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using definableFun_one
  | insert a t hat ih =>
    simpa only [Finset.prod_insert hat] using
      definableFun_mul (hf a (Finset.mem_insert_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma definable_ne {α : Type*} {f g : (α → ℕ+) → ℕ+}
    (hf : (∅ : Set ℕ+).DefinableFun mulLanguage f)
    (hg : (∅ : Set ℕ+).DefinableFun mulLanguage g) :
    (∅ : Set ℕ+).Definable mulLanguage {v | f v ≠ g v} :=
  (hf.ofPred_eq hg).compl

private lemma definable_imp {α : Type*} {P Q : (α → ℕ+) → Prop}
    (hP : (∅ : Set ℕ+).Definable mulLanguage {v | P v})
    (hQ : (∅ : Set ℕ+).Definable mulLanguage {v | Q v}) :
    (∅ : Set ℕ+).Definable mulLanguage {v | P v → Q v} := by
  convert hP.compl.union hQ using 1; ext v; exact imp_iff_not_or

private lemma definable_const_imp {α : Type*} (P : Prop) {Q : (α → ℕ+) → Prop}
    (hQ : (∅ : Set ℕ+).Definable mulLanguage {v | Q v}) :
    (∅ : Set ℕ+).Definable mulLanguage {v | P → Q v} := by
  by_cases hP : P
  · simpa only [hP, true_imp_iff] using hQ
  · convert Set.definable_univ using 1; ext v; simp [hP]

private lemma definable_forall_index {α ι : Type*} [Finite ι] {P : ι → (α → ℕ+) → Prop}
    (hP : ∀ i, (∅ : Set ℕ+).Definable mulLanguage {v | P i v}) :
    (∅ : Set ℕ+).Definable mulLanguage {v | ∀ i, P i v} := by
  convert Set.definable_iInter_of_finite hP using 1
  ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter]

private lemma definable_forall_fin {α : Type*} {k : ℕ}
    {P : (α → ℕ+) → (Fin k → ℕ+) → Prop}
    (hP : (∅ : Set ℕ+).Definable mulLanguage
      {w : α ⊕ Fin k → ℕ+ | P (w ∘ Sum.inl) (w ∘ Sum.inr)}) :
    (∅ : Set ℕ+).Definable mulLanguage {v | ∀ u : Fin k → ℕ+, P v u} := by
  convert hP.forall_of_finite using 1
  ext v; simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]

private lemma definable_exists_fin {α : Type*} {k : ℕ}
    {P : (α → ℕ+) → (Fin k → ℕ+) → Prop}
    (hP : (∅ : Set ℕ+).Definable mulLanguage
      {w : α ⊕ Fin k → ℕ+ | P (w ∘ Sum.inl) (w ∘ Sum.inr)}) :
    (∅ : Set ℕ+).Definable mulLanguage {v | ∃ u : Fin k → ℕ+, P v u} := by
  convert hP.exists_of_finite using 1
  ext v; simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]

private lemma definable_forall₁ {α : Type*} {P : (α → ℕ+) → ℕ+ → Prop}
    (hP : (∅ : Set ℕ+).Definable mulLanguage
      {w : α ⊕ Unit → ℕ+ | P (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    (∅ : Set ℕ+).Definable mulLanguage {v | ∀ x : ℕ+, P v x} := by
  convert hP.forall_of_finite using 1
  ext v; simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun h u ↦ h (u ()), fun h x ↦ h (fun _ ↦ x)⟩

private lemma definable_exists₁ {α : Type*} {P : (α → ℕ+) → ℕ+ → Prop}
    (hP : (∅ : Set ℕ+).Definable mulLanguage
      {w : α ⊕ Unit → ℕ+ | P (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    (∅ : Set ℕ+).Definable mulLanguage {v | ∃ x : ℕ+, P v x} := by
  convert hP.exists_of_finite using 1
  ext v; simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩, fun ⟨u, hu⟩ ↦ ⟨u (), hu⟩⟩

end DefinableCombinators

/-! ## Section 2: Parameter-Free Arithmetic Predicates on `ℕ+` -/

section ArithmeticPredicates

/-- Being equal to $1 \in \mathbb{N}_+$ is parameter-free definable in `mulLanguage`. -/
theorem definable_eq_one :
    (∅ : Set ℕ+).Definable mulLanguage {v : Fin 1 → ℕ+ | v 0 = 1} :=
  (dvar 0).ofPred_eq definableFun_one

/-- Divisibility $v_0 \mid v_1$ on `ℕ+` is parameter-free definable in `mulLanguage`. -/
theorem definable_dvd :
    (∅ : Set ℕ+).Definable mulLanguage {v : Fin 2 → ℕ+ | v 0 ∣ v 1} :=
  definable_exists₁
    ((dvar (Sum.inl 1)).ofPred_eq (definableFun_mul (dvar (Sum.inl 0)) (dvar (Sum.inr ()))))

private lemma definable_dvd_of {α : Type*} {f g : (α → ℕ+) → ℕ+}
    (hf : (∅ : Set ℕ+).DefinableFun mulLanguage f)
    (hg : (∅ : Set ℕ+).DefinableFun mulLanguage g) :
    (∅ : Set ℕ+).Definable mulLanguage {v | f v ∣ g v} := by
  have hmap : (∅ : Set ℕ+).DefinableMap mulLanguage (fun v : α → ℕ+ ↦ ![f v, g v]) :=
    fun i ↦ Fin.cases hf (fun j ↦ Fin.cases hg (fun k ↦ k.elim0) j) i
  exact definable_dvd.preimage_map hmap

/-- Multiplicative characterization of primality in `ℕ+`: $p$ is prime if and only if $p \ne 1$
and $p$ has no nontrivial factorizations $p = a \cdot b$. -/
theorem pnat_prime_iff (p : ℕ+) :
    p.Prime ↔ p ≠ 1 ∧ ∀ a b : ℕ+, p = a * b → a = 1 ∨ b = 1 := by
  constructor
  · intro hp
    refine ⟨hp.ne_one, fun a b hab ↦ ?_⟩
    rcases (PNat.dvd_prime hp).mp ⟨b, hab⟩ with rfl | rfl
    · exact Or.inl rfl
    · have hcoe : (a : ℕ) * (b : ℕ) = (a : ℕ) * 1 := by
        simpa only [PNat.mul_coe, Nat.mul_one] using (congrArg (fun x : ℕ+ ↦ (x : ℕ)) hab).symm
      exact Or.inr (PNat.coe_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left a.pos hcoe))
  · rintro ⟨hne, hmul⟩
    obtain ⟨q, hq, c, rfl⟩ := PNat.exists_prime_and_dvd hne
    rcases hmul q c rfl with rfl | rfl
    · exact absurd hq PNat.not_prime_one
    · simpa only [mul_one] using hq

/-- Primality on `ℕ+` is parameter-free definable in `mulLanguage`. -/
theorem definable_prime :
    (∅ : Set ℕ+).Definable mulLanguage {v : Fin 1 → ℕ+ | (v 0).Prime} := by
  have hchar : (∅ : Set ℕ+).Definable mulLanguage
      {v : Fin 1 → ℕ+ | v 0 ≠ 1 ∧ ∀ u : Fin 2 → ℕ+, v 0 = u 0 * u 1 → u 0 = 1 ∨ u 1 = 1} :=
    (definable_ne (dvar 0) definableFun_one).inter
      (definable_forall_fin (definable_imp
        ((dvar (Sum.inl 0)).ofPred_eq (definableFun_mul (dvar (Sum.inr 0)) (dvar (Sum.inr 1))))
        (((dvar (Sum.inr 0)).ofPred_eq definableFun_one).union
          ((dvar (Sum.inr 1)).ofPred_eq definableFun_one))))
  convert hchar using 1
  ext v; simp only [Set.mem_ofPred_eq, pnat_prime_iff]
  exact and_congr_right' ⟨fun h u ↦ h (u 0) (u 1), fun h a b ↦ h ![a, b]⟩

private lemma definable_prime_of {α : Type*} {f : (α → ℕ+) → ℕ+}
    (hf : (∅ : Set ℕ+).DefinableFun mulLanguage f) :
    (∅ : Set ℕ+).Definable mulLanguage {v | (f v).Prime} :=
  definable_prime.preimage_map fun _ ↦ hf

/-- Multiplicative characterization of prime powers on `ℕ+`: $p$ is prime and $u = p^k$ for some
$k \in \mathbb{N}$ if and only if $p$ is prime and no prime $q \ne p$ divides $u$. -/
theorem prime_and_exists_pow_iff (p u : ℕ+) :
    (p.Prime ∧ ∃ k : ℕ, u = p ^ k) ↔ p.Prime ∧ ∀ q : ℕ+, q.Prime → q ∣ u → q = p := by
  refine and_congr_right fun hp ↦ ?_
  let p' : Nat.Primes := ⟨(p : ℕ), hp⟩
  have hp' : p'.toPNat = p := Subtype.ext rfl
  constructor
  · rintro ⟨k, rfl⟩ q hq hqu
    let q' : Nat.Primes := ⟨(q : ℕ), hq⟩
    have hq' : q'.toPNat = q := Subtype.ext rfl
    have h1 : 1 ≤ valNat q' (p'.toPNat ^ k) := by
      rw [← pow_dvd_iff_le_valNat, pow_one, hq', hp']; exact hqu
    rw [valNat_pow] at h1
    have hqp : q' = p' := by
      by_contra hne; rw [valNat_toPNat_ne hne, mul_zero] at h1; omega
    rw [← hq', ← hp', hqp]
  · intro hall
    refine ⟨valNat p' u, ?_⟩
    rw [← hp', eq_iff_forall_valNat_eq]
    intro r
    by_cases hr : r = p'
    · subst hr; simp
    · rw [valNat_pow, valNat_toPNat_ne hr, mul_zero]
      by_contra hne
      have hdvd : r.toPNat ∣ u := by
        simpa only [pow_one] using (pow_dvd_iff_le_valNat r u 1).mpr (Nat.pos_of_ne_zero hne)
      exact hr (Nat.Primes.coe_pnat_injective (hp'.symm ▸ hall r.toPNat r.prop hdvd))

/-- The relation "$v_0$ is prime and $v_1 = v_0^k$ for some $k \in \mathbb{N}$" on `ℕ+` is
parameter-free definable in `mulLanguage`. -/
theorem definable_isPrimePow :
    (∅ : Set ℕ+).Definable mulLanguage
      {v : Fin 2 → ℕ+ | (v 0).Prime ∧ ∃ k : ℕ, v 1 = v 0 ^ k} := by
  have hchar : (∅ : Set ℕ+).Definable mulLanguage
      {v : Fin 2 → ℕ+ | (v 0).Prime ∧ ∀ q : ℕ+, q.Prime → q ∣ v 1 → q = v 0} :=
    (definable_prime_of (dvar 0)).inter
      (definable_forall₁ (definable_imp (definable_prime_of (dvar (Sum.inr ())))
        (definable_imp (definable_dvd_of (dvar (Sum.inr ())) (dvar (Sum.inl 1)))
          ((dvar (Sum.inr ())).ofPred_eq (dvar (Sum.inl 0))))))
  convert hchar using 1; ext v; exact prime_and_exists_pow_iff (v 0) (v 1)

private lemma definable_isPrimePow_of {α : Type*} {f g : (α → ℕ+) → ℕ+}
    (hf : (∅ : Set ℕ+).DefinableFun mulLanguage f)
    (hg : (∅ : Set ℕ+).DefinableFun mulLanguage g) :
    (∅ : Set ℕ+).Definable mulLanguage {v | (f v).Prime ∧ ∃ k : ℕ, g v = f v ^ k} := by
  have hmap : (∅ : Set ℕ+).DefinableMap mulLanguage (fun v : α → ℕ+ ↦ ![f v, g v]) :=
    fun i ↦ Fin.cases hf (fun j ↦ Fin.cases hg (fun k ↦ k.elim0) j) i
  exact definable_isPrimePow.preimage_map hmap

/-- Multiplicative characterization of the $p$-primary part $p^{V_p(w)}$ of $w \in \mathbb{N}_+$:
$p_0$ is prime and $u = p_0^{V_{p_0}(w)}$ if and only if $u$ is a power of the prime $p_0$ dividing
$w$ while $p_0 \cdot u \nmid w$. -/
theorem primaryPart_iff (p₀ w u : ℕ+) :
    (∃ hp : (p₀ : ℕ).Prime, u = Nat.Primes.toPNat ⟨p₀, hp⟩ ^ valNat ⟨p₀, hp⟩ w) ↔
      ((p₀.Prime ∧ ∃ k : ℕ, u = p₀ ^ k) ∧ u ∣ w ∧ ¬ p₀ * u ∣ w) := by
  constructor
  · rintro ⟨hp, rfl⟩
    set p : Nat.Primes := ⟨p₀, hp⟩
    have hp₀ : p.toPNat = p₀ := Subtype.ext rfl
    have hmul : p₀ * p.toPNat ^ valNat p w = p.toPNat ^ (valNat p w + 1) := by
      rw [← hp₀, pow_succ']
    refine ⟨⟨hp, valNat p w, by rw [hp₀]⟩, (pow_dvd_iff_le_valNat p w (valNat p w)).mpr le_rfl, ?_⟩
    rw [hmul, pow_dvd_iff_le_valNat]; omega
  · rintro ⟨⟨hp, k, rfl⟩, huw, hndvd⟩
    have hp_nat : (p₀ : ℕ).Prime := hp
    set p : Nat.Primes := ⟨p₀, hp_nat⟩
    have hp₀ : p.toPNat = p₀ := Subtype.ext rfl
    have hle : k ≤ valNat p w := by rw [← pow_dvd_iff_le_valNat, hp₀]; exact huw
    have hlt : ¬ k + 1 ≤ valNat p w := by rw [← pow_dvd_iff_le_valNat, pow_succ', hp₀]; exact hndvd
    have hk : k = valNat p w := by omega
    refine ⟨hp_nat, ?_⟩
    change p₀ ^ k = p.toPNat ^ valNat p w
    rw [hp₀, hk]

/-- The ternary $p$-primary part relation "$v_0$ is prime and $v_2 = v_0^{V_{v_0}(v_1)}$" on `ℕ+`
is parameter-free definable in `mulLanguage`. -/
theorem definable_primaryPart :
    (∅ : Set ℕ+).Definable mulLanguage
      {v : Fin 3 → ℕ+ | ∃ hp : (v 0 : ℕ).Prime,
        v 2 = Nat.Primes.toPNat ⟨v 0, hp⟩ ^ valNat ⟨v 0, hp⟩ (v 1)} := by
  have hchar : (∅ : Set ℕ+).Definable mulLanguage
      {v : Fin 3 → ℕ+ |
        ((v 0).Prime ∧ ∃ k : ℕ, v 2 = v 0 ^ k) ∧ v 2 ∣ v 1 ∧ ¬ v 0 * v 2 ∣ v 1} :=
    (definable_isPrimePow_of (dvar 0) (dvar 2)).inter
      ((definable_dvd_of (dvar 2) (dvar 1)).inter
        (definable_dvd_of (definableFun_mul (dvar 0) (dvar 2)) (dvar 1)).compl)
  convert hchar using 1; ext v; exact primaryPart_iff (v 0) (v 1) (v 2)

private lemma definable_primaryPart_of {α : Type*} {f g h : (α → ℕ+) → ℕ+}
    (hf : (∅ : Set ℕ+).DefinableFun mulLanguage f)
    (hg : (∅ : Set ℕ+).DefinableFun mulLanguage g)
    (hh : (∅ : Set ℕ+).DefinableFun mulLanguage h) :
    (∅ : Set ℕ+).Definable mulLanguage
      {v | ∃ hp : (f v : ℕ).Prime,
        h v = Nat.Primes.toPNat ⟨f v, hp⟩ ^ valNat ⟨f v, hp⟩ (g v)} := by
  have hmap : (∅ : Set ℕ+).DefinableMap mulLanguage (fun v : α → ℕ+ ↦ ![f v, g v, h v]) :=
    fun i ↦ Fin.cases hf
      (fun j ↦ Fin.cases hg (fun k ↦ Fin.cases hh (fun l ↦ l.elim0) k) j) i
  exact definable_primaryPart.preimage_map hmap

end ArithmeticPredicates

/-! ## Section 3: Linear and Semilinear Valuation Conditions -/

section LinearAndSemilinearValVec

private lemma exists_matrix_mulVec_valVec_iff {d m : ℕ} (a : Fin d → ℕ)
    (B : Matrix (Fin d) (Fin m) ℕ) (p₀ : ℕ+) (w : Fin d → ℕ+) :
    (∃ hp : (p₀ : ℕ).Prime, valVec ⟨p₀, hp⟩ w ∈ { a + B *ᵥ c | c : Fin m → ℕ }) ↔
      p₀.Prime ∧
        ∃ u : Fin d → ℕ+,
          (∀ j : Fin d, ∃ hp : (p₀ : ℕ).Prime,
            u j = Nat.Primes.toPNat ⟨p₀, hp⟩ ^ valNat ⟨p₀, hp⟩ (w j)) ∧
          ∃ z : Fin m → ℕ+,
            (∀ r : Fin m, p₀.Prime ∧ ∃ k : ℕ, z r = p₀ ^ k) ∧
            ∀ j : Fin d, u j = p₀ ^ a j * ∏ r : Fin m, z r ^ B j r := by
  constructor
  · rintro ⟨hp, c, hc⟩
    set p : Nat.Primes := ⟨p₀, hp⟩
    have hp₀ : p.toPNat = p₀ := Subtype.ext rfl
    refine ⟨hp, fun j ↦ p.toPNat ^ valNat p (w j), fun j ↦ ⟨hp, rfl⟩,
      fun r ↦ p₀ ^ c r, fun r ↦ ⟨hp, c r, rfl⟩, fun j ↦ ?_⟩
    have hcj : a j + ∑ r : Fin m, B j r * c r = valNat p (w j) := by
      simpa only [Pi.add_apply, mulVec, dotProduct, valVec_apply] using congrFun hc j
    have hprod : (∏ r : Fin m, (p₀ ^ c r) ^ B j r) = p₀ ^ (∑ r : Fin m, B j r * c r) := by
      calc
        (∏ r : Fin m, (p₀ ^ c r) ^ B j r)
          = ∏ r : Fin m, p₀ ^ (B j r * c r) :=
              Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
        _ = p₀ ^ (∑ r : Fin m, B j r * c r) :=
              Finset.prod_pow_eq_pow_sum Finset.univ (fun r ↦ B j r * c r) p₀
    rw [hprod, ← pow_add, hcj, hp₀]
  · rintro ⟨hp, u, hu, z, _, heq⟩
    have hp_nat : (p₀ : ℕ).Prime := hp
    let p : Nat.Primes := ⟨p₀, hp_nat⟩
    have hp₀ : p.toPNat = p₀ := Subtype.ext rfl
    refine ⟨hp_nat, fun r ↦ valNat p (z r), ?_⟩
    change a + B *ᵥ (fun r ↦ valNat p (z r)) = valVec p w
    ext j
    obtain ⟨hp', huj⟩ := hu j
    have hp_eq : (⟨p₀, hp'⟩ : Nat.Primes) = p := rfl
    rw [hp_eq] at huj
    have hval := congrArg (valNat p) (heq j)
    rw [huj, ← hp₀] at hval
    simpa only [Pi.add_apply, mulVec, dotProduct, valVec_apply, valNat_mul, valNat_pow,
      valNat_toPNat_self, mul_one, valNat_prod] using hval.symm

/-- For every linear set $L \subseteq \mathbb{N}^d$, the relation "$v_{\mathrm{none}}$ is prime and
$V_{v_{\mathrm{none}}}(v \circ \mathrm{some}) \in L$" is parameter-free definable in `mulLanguage`.
-/
theorem IsLinearSet.definable_valVec {d : ℕ} {L : Set (Fin d → ℕ)} (hL : IsLinearSet L) :
    (∅ : Set ℕ+).Definable mulLanguage
      {v : Option (Fin d) → ℕ+ | ∃ hp : (v none : ℕ).Prime,
        valVec ⟨v none, hp⟩ (fun i ↦ v (some i)) ∈ L} := by
  obtain ⟨a, m, B, rfl⟩ := Nat.isLinearSet_iff_exists_matrix.mp hL
  have hdef : (∅ : Set ℕ+).Definable mulLanguage
      {v : Option (Fin d) → ℕ+ |
        (v none).Prime ∧
          ∃ u : Fin d → ℕ+,
            (∀ j : Fin d, ∃ hp : (v none : ℕ).Prime,
              u j = Nat.Primes.toPNat ⟨v none, hp⟩ ^ valNat ⟨v none, hp⟩ (v (some j))) ∧
            ∃ z : Fin m → ℕ+,
              (∀ r : Fin m, (v none).Prime ∧ ∃ k : ℕ, z r = v none ^ k) ∧
              ∀ j : Fin d, u j = v none ^ a j * ∏ r : Fin m, z r ^ B j r} :=
    (definable_prime_of (dvar none)).inter
      (definable_exists_fin
        ((definable_forall_index fun j ↦
          definable_primaryPart_of (dvar (Sum.inl none)) (dvar (Sum.inl (some j)))
            (dvar (Sum.inr j))).inter
        (definable_exists_fin
          ((definable_forall_index fun r ↦
            definable_isPrimePow_of (dvar (Sum.inl (Sum.inl none))) (dvar (Sum.inr r))).inter
          (definable_forall_index fun j ↦
            (dvar (Sum.inl (Sum.inr j))).ofPred_eq
              (definableFun_mul
                (definableFun_pow (dvar (Sum.inl (Sum.inl none))) (a j))
                (definableFun_finset_prod Finset.univ fun r _ ↦
                  definableFun_pow (dvar (Sum.inr r)) (B j r))))))))
  convert hdef using 1
  ext v; exact exists_matrix_mulVec_valVec_iff a B (v none) (fun i ↦ v (some i))

/-- For every semilinear set $\alpha \subseteq \mathbb{N}^d$, the relation "$v_{\mathrm{none}}$ is
prime and $V_{v_{\mathrm{none}}}(v \circ \mathrm{some}) \in \alpha$" is parameter-free definable in
`mulLanguage`. -/
theorem IsSemilinearSet.definable_valVec {d : ℕ} {α : Set (Fin d → ℕ)}
    (hα : IsSemilinearSet α) :
    (∅ : Set ℕ+).Definable mulLanguage
      {v : Option (Fin d) → ℕ+ | ∃ hp : (v none : ℕ).Prime,
        valVec ⟨v none, hp⟩ (fun i ↦ v (some i)) ∈ α} := by
  obtain ⟨S, hS, rfl⟩ := isSemilinearSet_iff.mp hα
  have hunion :
      (∅ : Set ℕ+).Definable mulLanguage
        (⋃ t : S, {v : Option (Fin d) → ℕ+ | ∃ hp : (v none : ℕ).Prime,
          valVec ⟨v none, hp⟩ (fun i ↦ v (some i)) ∈ t.1}) :=
    Set.definable_iUnion_of_finite fun t ↦ IsLinearSet.definable_valVec (hS t.1 t.2)
  convert hunion using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_sUnion, Finset.mem_coe, Set.mem_iUnion, Subtype.exists]
  exact ⟨fun ⟨hp, t, ht, hmem⟩ ↦ ⟨t, ht, hp, hmem⟩, fun ⟨t, ht, hp, hmem⟩ ↦ ⟨hp, t, ht, hmem⟩⟩

end LinearAndSemilinearValVec

/-! ## Section 4: Definability of Skolemian and Semiskolemian Sets -/

section SkolemianDefinability

private lemma mem_skolemDef_iff_pnat {d n : ℕ} {αs : Fin n → Set (Fin d → ℕ)}
    {α : Set (Fin d → ℕ)} (h0α : (0 : Fin d → ℕ) ∈ α) (w : Fin d → ℕ+) :
    w ∈ skolemDef αs α ↔
      ∃ ps : Fin n → ℕ+,
        (∀ i : Fin n, (ps i).Prime) ∧
        (∀ i j : Fin n, i ≠ j → ps i ≠ ps j) ∧
        (∀ i : Fin n, ∃ hp : (ps i : ℕ).Prime, valVec ⟨ps i, hp⟩ w ∈ αs i) ∧
        ∀ q : ℕ+, q.Prime → (∀ i : Fin n, q ≠ ps i) →
          ∃ hq : (q : ℕ).Prime, valVec ⟨q, hq⟩ w ∈ α := by
  rw [mem_skolemDef_iff_valVec_all h0α]
  constructor
  · rintro ⟨ps, hps, hvs, hrest⟩
    refine ⟨fun i ↦ (ps i).toPNat, fun i ↦ (ps i).prop,
      fun i j hij heq ↦ hij (hps (Nat.Primes.coe_pnat_injective heq)),
      fun i ↦ ⟨(ps i).prop, hvs i⟩, fun q hq hne ↦ ?_⟩
    let q' : Nat.Primes := ⟨(q : ℕ), hq⟩
    have hnot : q' ∉ Set.range ps := by
      rintro ⟨i, hi⟩
      exact hne i (Subtype.ext (congrArg (fun r : Nat.Primes ↦ (r : ℕ)) hi.symm))
    exact ⟨hq, hrest q' hnot⟩
  · rintro ⟨ps', hprime, hdistinct, hvs, hrest⟩
    let ps : Fin n → Nat.Primes := fun i ↦ ⟨(ps' i : ℕ), hprime i⟩
    have hps_inj : Function.Injective ps := by
      intro i j hij
      by_contra hne
      have hval : (ps' i : ℕ) = (ps' j : ℕ) := congrArg (fun r : Nat.Primes ↦ (r : ℕ)) hij
      exact hdistinct i j hne (Subtype.ext hval)
    refine ⟨ps, hps_inj, fun i ↦ (hvs i).2, fun q hq_range ↦ ?_⟩
    have hne : ∀ i : Fin n, q.toPNat ≠ ps' i := by
      intro i heq
      have hval : (q : ℕ) = (ps' i : ℕ) := congrArg Subtype.val heq
      exact hq_range ⟨i, Subtype.ext hval.symm⟩
    exact (hrest q.toPNat q.prop hne).2

/-- For semilinear sets $\alpha_1, \ldots, \alpha_n, \alpha \subseteq \mathbb{N}^d$ with
$\mathbf{0} \in \alpha$, $\mathrm{Def}(\alpha_1, \ldots, \alpha_n; \alpha)$ is parameter-free
definable in `mulLanguage`. -/
theorem definable_skolemDef {d n : ℕ} {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    (hαs : ∀ i, IsSemilinearSet (αs i)) (hα : IsSemilinearSet α)
    (h0α : (0 : Fin d → ℕ) ∈ α) :
    (∅ : Set ℕ+).Definable mulLanguage (skolemDef αs α) := by
  have hval_i : ∀ i : Fin n, (∅ : Set ℕ+).Definable mulLanguage
      {z : Fin d ⊕ Fin n → ℕ+ |
        ∃ hp : (z (Sum.inr i) : ℕ).Prime, valVec ⟨z (Sum.inr i), hp⟩ (z ∘ Sum.inl) ∈ αs i} :=
    fun i ↦ (IsSemilinearSet.definable_valVec (hαs i)).preimage_comp
      (Option.elim · (Sum.inr i) Sum.inl)
  have hval_q : (∅ : Set ℕ+).Definable mulLanguage
      {y : (Fin d ⊕ Fin n) ⊕ Unit → ℕ+ |
        ∃ hq : (y (Sum.inr ()) : ℕ).Prime,
          valVec ⟨y (Sum.inr ()), hq⟩ (y ∘ Sum.inl ∘ Sum.inl) ∈ α} :=
    (IsSemilinearSet.definable_valVec hα).preimage_comp
      (Option.elim · (Sum.inr ()) (Sum.inl ∘ Sum.inl))
  have hdef : (∅ : Set ℕ+).Definable mulLanguage
      {w : Fin d → ℕ+ |
        ∃ ps : Fin n → ℕ+,
          (∀ i : Fin n, (ps i).Prime) ∧
          (∀ i j : Fin n, i ≠ j → ps i ≠ ps j) ∧
          (∀ i : Fin n, ∃ hp : (ps i : ℕ).Prime, valVec ⟨ps i, hp⟩ w ∈ αs i) ∧
          ∀ q : ℕ+, q.Prime → (∀ i : Fin n, q ≠ ps i) →
            ∃ hq : (q : ℕ).Prime, valVec ⟨q, hq⟩ w ∈ α} :=
    definable_exists_fin
      ((definable_forall_index fun i ↦ definable_prime_of (dvar (Sum.inr i))).inter
        ((definable_forall_index fun i ↦ definable_forall_index fun j ↦
          definable_const_imp (i ≠ j) (definable_ne (dvar (Sum.inr i)) (dvar (Sum.inr j)))).inter
          ((definable_forall_index hval_i).inter
            (definable_forall₁ (definable_imp (definable_prime_of (dvar (Sum.inr ())))
              (definable_imp
                (definable_forall_index fun i ↦
                  definable_ne (dvar (Sum.inr ())) (dvar (Sum.inl (Sum.inr i))))
                hval_q))))))
  convert hdef using 1
  ext w; exact mem_skolemDef_iff_pnat h0α w

/-- For any semilinear set $\alpha \subseteq \mathbb{N}^d$ with $\mathbf{0} \in \alpha$,
$\mathrm{Def}(\alpha)$ is parameter-free definable in `mulLanguage`. -/
theorem definable_skolemDefZero {d : ℕ} {α : Set (Fin d → ℕ)}
    (hα : IsSemilinearSet α) (h0α : (0 : Fin d → ℕ) ∈ α) :
    (∅ : Set ℕ+).Definable mulLanguage (skolemDefZero α) := by
  rw [skolemDefZero_def]
  exact definable_skolemDef (fun i ↦ i.elim0) hα h0α

/-- Every skolemian subset $S \subseteq (\mathbb{N}_+)^d$ is parameter-free definable in Skolem
arithmetic (`mulLanguage` on `ℕ+`). -/
theorem IsSkolemian.definable {d : ℕ} {S : Set (Fin d → ℕ+)} (hS : IsSkolemian S) :
    (∅ : Set ℕ+).Definable mulLanguage S := by
  obtain ⟨n, αs, α, hαs, hα, h0α, _, rfl⟩ := isSkolemian_iff.mp hS
  exact definable_skolemDef hαs hα h0α

/-- Every semiskolemian subset $S \subseteq (\mathbb{N}_+)^d$ is parameter-free definable in Skolem
arithmetic (`mulLanguage` on `ℕ+`). -/
theorem IsSemiskolemian.definable {d : ℕ} {S : Set (Fin d → ℕ+)} (hS : IsSemiskolemian S) :
    (∅ : Set ℕ+).Definable mulLanguage S := by
  obtain ⟨m, Ss, hSs, rfl⟩ := isSemiskolemian_iff.mp hS
  exact Set.definable_iUnion_of_finite fun j ↦ (hSs j).definable

end SkolemianDefinability

end Papers.arxiv_2510_02062
