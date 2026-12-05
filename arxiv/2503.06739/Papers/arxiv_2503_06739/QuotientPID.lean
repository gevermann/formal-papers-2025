module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, Luca
   Mesiti, "$\mu$-elements: An extension of essential elements", arXiv:2503.06739 (v1),
   https://arxiv.org/abs/2503.06739v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MultiplicativeLattice.Noether
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2503_06739.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Characterizations of $\mu$-Elements in Quotients of Principal Ideal Domains and $\mathbb{Z}_n$

This module formalizes the characterizations of essential elements and $\mu$-elements in the
quantales of ideals of quotient rings $R / (a)$ of principal ideal domains and of $\mathbb{Z}_n$,
together with concrete applications to $\mathbb{Z}_{900}$, $\mathbb{Z}_{180}$, and
$\mathbb{R}[X] / (X^2(X + 1)(X + 2))$, from Caviglia, Goswami, and Mesiti,
*$\mu$-elements: An extension of essential elements* (`arXiv:2503.06739v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2503_06739.exists_exponents_span_quotient_pid`,
  `Papers.arxiv_2503_06739.quotientPIDIdealOrderIso`,
  `Papers.arxiv_2503_06739.isEssentialElement_span_quotient_pid_iff`,
  `Papers.arxiv_2503_06739.isIrreducibleElement_span_quotient_pid_iff`,
  `Papers.arxiv_2503_06739.isMuElement_span_quotient_pid_iff`: characterization in $R / (a)$.
- `Papers.arxiv_2503_06739.exists_prime_pow_factorization_of_two_le`,
  `Papers.arxiv_2503_06739.span_natCast_gcd_zmod`,
  `Papers.arxiv_2503_06739.span_singleton_zmod_eq_span_gcd`,
  `Papers.arxiv_2503_06739.exists_exponents_span_zmod`,
  `Papers.arxiv_2503_06739.isEssentialElement_span_zmod_iff`,
  `Papers.arxiv_2503_06739.isIrreducibleElement_span_zmod_iff`,
  `Papers.arxiv_2503_06739.isMuElement_span_zmod_iff`: characterization in `Ideal (ZMod n)`.
- `Papers.arxiv_2503_06739.span_six_mul_span_ten_zmod900`,
  `Papers.arxiv_2503_06739.not_isMuElement_mul_zmod900`,
  `Papers.arxiv_2503_06739.isMaximal_span_five_zmod180`,
  `Papers.arxiv_2503_06739.jacobsonRadical_ideal_zmod180`,
  `Papers.arxiv_2503_06739.isMuElement_span_poly_quotient`,
  `Papers.arxiv_2503_06739.not_isMuElement_span_poly_quotient`: concrete examples.

## Source correspondence

Corresponds to `muel.tex` (`arXiv:2503.06739v1`), Section 5
(`\label{chmu}`, lines 534--580 and 633--636): Theorems `\label{charzn}` and `\label{charquopid}`,
Example `\label{exprodmuel}`, the examples on $\mathbb{Z}_{180}$ and
$\mathbb{R}[X] / (X^2(X + 1)(X + 2))$, and the irreducibility remark on $R / (a)$.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_06739

/-! ### Dual Exponent Box Lattice `(Set.Iic m)ᵒᵈ` -/

private def singleUnit {k : ℕ} {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) (i : Fin k) : Set.Iic m :=
  ⟨fun r ↦ if r = i then 1 else 0, fun r ↦ by
    dsimp only; split_ifs with hr; · exact hr ▸ hm r
    · exact Nat.zero_le _⟩

private lemma toDual_iic_eq_bot_iff {k : ℕ} {m : Fin k → ℕ} (e : Set.Iic m) :
    OrderDual.toDual e = ⊥ ↔ ∀ i : Fin k, e.1 i = m i := by
  change e = ⊤ ↔ ∀ i : Fin k, e.1 i = m i
  rw [Subtype.ext_iff, funext_iff]; rfl

private lemma toDual_iic_ne_bot_iff {k : ℕ} {m : Fin k → ℕ} (e : Set.Iic m) :
    OrderDual.toDual e ≠ ⊥ ↔ ∃ i : Fin k, e.1 i < m i := by
  rw [ne_eq, toDual_iic_eq_bot_iff]; push Not
  exact exists_congr fun i ↦ (e.2 i).lt_iff_ne.symm

private lemma isEssentialElement_toDual_iic_iff {k : ℕ} {m : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    (e : Set.Iic m) :
    IsEssentialElement (OrderDual.toDual e) ↔ ∀ i : Fin k, e.1 i < m i := by
  rw [isEssentialElement_iff]
  refine ⟨fun he i ↦ ?_, fun he y hy ↦ ?_⟩
  · let f : Set.Iic m := ⟨fun r ↦ if r = i then m i - 1 else m r, fun r ↦ by
      dsimp only; split_ifs with hr; · exact hr ▸ Nat.sub_le (m r) 1
      · exact le_rfl⟩
    have hf_ne := (toDual_iic_ne_bot_iff f).mpr ⟨i, by simp [f, Nat.sub_lt (hm i) Nat.one_pos]⟩
    obtain ⟨r, hr⟩ := (toDual_iic_ne_bot_iff (e ⊔ f)).mp (he (OrderDual.toDual f) hf_ne)
    change max (e.1 r) (f.1 r) < m r at hr
    by_cases hri : r = i
    · exact hri ▸ (le_max_left _ _).trans_lt hr
    · exfalso; simp [f, hri] at hr
  · obtain ⟨y', rfl⟩ : ∃ y' : Set.Iic m, OrderDual.toDual y' = y := ⟨OrderDual.ofDual y, rfl⟩
    obtain ⟨i, hi⟩ := (toDual_iic_ne_bot_iff y').mp hy
    exact (toDual_iic_ne_bot_iff (e ⊔ y')).mpr ⟨i, max_lt (he i) hi⟩

private lemma isMuElement_toDual_iic_iff {k : ℕ} {m : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    (e : Set.Iic m) :
    IsMuElement (OrderDual.toDual e) ↔
      ¬ ∃ i j s : Fin k, i ≠ j ∧ e.1 i < m i ∧ e.1 j < m j ∧ e.1 s = m s := by
  constructor
  · rintro he ⟨i, j, s, hij, hei, hej, hes⟩
    have hsi : i ≠ s := fun h ↦ (h ▸ hei).ne hes
    have hsj : j ≠ s := fun h ↦ (h ▸ hej).ne hes
    let y : Set.Iic m := ⟨fun r ↦ if r = s then 0 else if r = j then e.1 j else m r, fun r ↦ by
      dsimp only; split_ifs with hrs hrj; · exact Nat.zero_le _
      · exact hrj ▸ e.2 r
      · exact le_rfl⟩
    let z : Set.Iic m := ⟨fun r ↦ if r = s then 0 else if r = i then e.1 i else m r, fun r ↦ by
      dsimp only; split_ifs with hrs hri; · exact Nat.zero_le _
      · exact hri ▸ e.2 r
      · exact le_rfl⟩
    have hyz := (toDual_iic_ne_bot_iff (y ⊔ z)).mpr ⟨s, by simp [y, z, hm s]⟩
    have hey := (toDual_iic_ne_bot_iff (e ⊔ y)).mpr ⟨j, by simp [y, hsj, hej]⟩
    have hez := (toDual_iic_ne_bot_iff (e ⊔ z)).mpr ⟨i, by simp [z, hsi, hei]⟩
    have hbot : OrderDual.toDual e ⊓ (OrderDual.toDual y ⊓ OrderDual.toDual z) = ⊥ := by
      refine (toDual_iic_eq_bot_iff (e ⊔ (y ⊔ z))).mpr fun r ↦ ?_
      change max (e.1 r) (max (y.1 r) (z.1 r)) = m r
      by_cases hrs : r = s
      · subst hrs; simp [y, z, hes]
      · by_cases hrj : r = j
        · subst hrj; have hri : r ≠ i := hij.symm; simp [y, z, hrs, hri, e.2 r]
        · simp only [y, hrs, hrj, ↓reduceIte]
          exact le_antisymm (max_le (e.2 r) (max_le le_rfl (z.2 r)))
            ((le_max_left (m r) (z.1 r)).trans (le_max_right _ _))
    exact isMuElement_iff_forall_two.mp he _ _ hyz hey hez hbot
  · intro hnot
    by_cases hall : ∀ s : Fin k, e.1 s < m s
    · exact ((isEssentialElement_toDual_iic_iff hm e).mpr hall).isMuElement
    · push Not at hall; obtain ⟨s, hs_le⟩ := hall
      have hes : e.1 s = m s := le_antisymm (e.2 s) hs_le
      rw [isMuElement_iff_forall_two]; intro y z _ hey hez
      obtain ⟨y', rfl⟩ : ∃ y' : Set.Iic m, OrderDual.toDual y' = y := ⟨OrderDual.ofDual y, rfl⟩
      obtain ⟨z', rfl⟩ : ∃ z' : Set.Iic m, OrderDual.toDual z' = z := ⟨OrderDual.ofDual z, rfl⟩
      obtain ⟨i, hi⟩ := (toDual_iic_ne_bot_iff (e ⊔ y')).mp hey
      obtain ⟨j, hj⟩ := (toDual_iic_ne_bot_iff (e ⊔ z')).mp hez
      change max (e.1 i) (y'.1 i) < m i at hi; change max (e.1 j) (z'.1 j) < m j at hj
      have hei : e.1 i < m i := (le_max_left _ _).trans_lt hi
      have hej : e.1 j < m j := (le_max_left _ _).trans_lt hj
      have hij : i = j := by by_contra hne; exact hnot ⟨i, j, s, hne, hei, hej, hes⟩
      subst hij
      exact (toDual_iic_ne_bot_iff (e ⊔ (y' ⊔ z'))).mpr
        ⟨i, max_lt hei (max_lt ((le_max_right _ _).trans_lt hi) ((le_max_right _ _).trans_lt hj))⟩

private lemma orderIso_isIrreducibleElement_iff {L M : Type*} [SemilatticeInf L] [OrderBot L]
    [SemilatticeInf M] [OrderBot M] (iso : L ≃o M) {x : L} :
    IsIrreducibleElement (iso x) ↔ IsIrreducibleElement x := by
  rw [isIrreducibleElement_iff, isIrreducibleElement_iff]
  have hbot : ∀ a : L, iso a = ⊥ ↔ a = ⊥ := fun a ↦ by rw [← iso.map_bot, iso.eq_iff_eq]
  refine ⟨fun hx y z hyx hzx hyz ↦ ?_, fun hx y z hyx hzx hyz ↦ ?_⟩
  · rcases hx (iso y) (iso z) (iso.le_iff_le.mpr hyx) (iso.le_iff_le.mpr hzx)
        (by rw [← iso.map_inf, hyz, iso.map_bot]) with hy | hz
    · exact Or.inl ((hbot y).mp hy)
    · exact Or.inr ((hbot z).mp hz)
  · have hy' : iso.symm y ≤ x := (iso.symm_apply_le).mpr hyx
    have hz' : iso.symm z ≤ x := (iso.symm_apply_le).mpr hzx
    have hyz' : iso.symm y ⊓ iso.symm z = ⊥ := by
      rw [← iso.symm.map_inf, hyz, iso.symm.map_bot]
    rcases hx (iso.symm y) (iso.symm z) hy' hz' hyz' with hy0 | hz0
    · exact Or.inl (by simpa [hy0] using iso.apply_symm_apply y |>.symm)
    · exact Or.inr (by simpa [hz0] using iso.apply_symm_apply z |>.symm)

private lemma isIrreducibleElement_toDual_iic_iff {k : ℕ} {m : Fin k → ℕ} (e : Set.Iic m) :
    IsIrreducibleElement (OrderDual.toDual e) ↔
      ¬ ∃ i j : Fin k, i ≠ j ∧ e.1 i < m i ∧ e.1 j < m j := by
  rw [isIrreducibleElement_iff]
  refine ⟨fun he ⟨i, j, hij, hei, hej⟩ ↦ ?_, fun hnot y z hye hze hyz ↦ ?_⟩
  · let y : Set.Iic m := ⟨fun r ↦ if r = j then e.1 j else m r, fun r ↦ by
      dsimp only; split_ifs with hr; · exact hr ▸ e.2 r
      · exact le_rfl⟩
    let z : Set.Iic m := ⟨fun r ↦ if r = i then e.1 i else m r, fun r ↦ by
      dsimp only; split_ifs with hr; · exact hr ▸ e.2 r
      · exact le_rfl⟩
    have hye : OrderDual.toDual y ≤ OrderDual.toDual e := fun r ↦ by
      change e.1 r ≤ (if r = j then e.1 j else m r)
      split_ifs with hr <;> [exact hr ▸ le_rfl; exact e.2 r]
    have hze : OrderDual.toDual z ≤ OrderDual.toDual e := fun r ↦ by
      change e.1 r ≤ (if r = i then e.1 i else m r)
      split_ifs with hr <;> [exact hr ▸ le_rfl; exact e.2 r]
    have hyz : OrderDual.toDual y ⊓ OrderDual.toDual z = ⊥ := by
      refine (toDual_iic_eq_bot_iff (y ⊔ z)).mpr fun r ↦ ?_
      change max (y.1 r) (z.1 r) = m r
      by_cases hrj : r = j
      · subst hrj; have hri : r ≠ i := hij.symm; simp [y, z, hri, e.2 r]
      · simp only [y, hrj, ↓reduceIte]
        exact le_antisymm (max_le le_rfl (z.2 r)) (le_max_left _ _)
    rcases he (OrderDual.toDual y) (OrderDual.toDual z) hye hze hyz with hy0 | hz0
    · exact absurd ((toDual_iic_eq_bot_iff y).mp hy0 j) (by simp [y, hej.ne])
    · exact absurd ((toDual_iic_eq_bot_iff z).mp hz0 i) (by simp [z, hei.ne])
  · by_contra! hne
    rcases hne with ⟨hy0, hz0⟩
    obtain ⟨y', rfl⟩ : ∃ y' : Set.Iic m, OrderDual.toDual y' = y := ⟨OrderDual.ofDual y, rfl⟩
    obtain ⟨z', rfl⟩ : ∃ z' : Set.Iic m, OrderDual.toDual z' = z := ⟨OrderDual.ofDual z, rfl⟩
    obtain ⟨i, hi⟩ := (toDual_iic_ne_bot_iff y').mp hy0
    obtain ⟨j, hj⟩ := (toDual_iic_ne_bot_iff z').mp hz0
    have hei : e.1 i < m i := lt_of_le_of_lt (hye i) hi
    have hej : e.1 j < m j := lt_of_le_of_lt (hze j) hj
    have hij : i = j := by by_contra hne; exact hnot ⟨i, j, hne, hei, hej⟩
    subst hij
    have hall := (toDual_iic_eq_bot_iff (y' ⊔ z')).mp hyz i
    exact (max_lt hi hj).ne hall

private lemma isCoatom_toDual_iic_iff {k : ℕ} {m : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    (e : Set.Iic m) :
    IsCoatom (OrderDual.toDual e) ↔ ∃ i : Fin k, e = singleUnit hm i := by
  change IsAtom e ↔ _
  refine ⟨fun ha ↦ ?_, ?_⟩
  · have hne : ∃ i : Fin k, 0 < e.1 i := by
      by_contra h0; push Not at h0
      exact ha.1 (Subtype.ext (funext fun r ↦ Nat.eq_zero_of_le_zero (h0 r)))
    obtain ⟨i, hi⟩ := hne
    have hu_ne : singleUnit hm i ≠ ⊥ := fun hbot ↦ by
      have := congrFun (congrArg Subtype.val hbot) i; simp [singleUnit] at this
    have hue : singleUnit hm i ≤ e := fun r ↦ by
      change (if r = i then 1 else 0) ≤ e.1 r; split_ifs with hr <;> [exact hr ▸ hi; simp]
    exact ⟨i, ((ha.le_iff.mp hue).resolve_left hu_ne).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨fun hbot ↦ by have := congrFun (congrArg Subtype.val hbot) i; simp [singleUnit] at this,
      fun f hfe ↦ Subtype.ext (funext fun r ↦ ?_)⟩
    change f.1 r = 0
    have hle : f.1 r ≤ (singleUnit hm i).1 r := hfe.le r
    by_cases hri : r = i
    · subst hri; simp only [singleUnit, ↓reduceIte] at hle
      refine (Nat.le_one_iff_eq_zero_or_eq_one.mp hle).resolve_right fun h1 ↦ hfe.ne (Subtype.ext
        (funext fun s ↦ ?_))
      by_cases hsi : s = r
      · subst hsi; simpa [singleUnit] using h1
      · have hs_le := hfe.le s; simp only [singleUnit, hsi, ↓reduceIte] at hs_le ⊢
        exact Nat.eq_zero_of_le_zero hs_le
    · simp only [singleUnit, hri, ↓reduceIte] at hle; exact Nat.eq_zero_of_le_zero hle

private lemma jacobsonRadical_of_iic_orderIso {L : Type*} [CompleteLattice L] {k : ℕ}
    {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) (iso : (Set.Iic m)ᵒᵈ ≃o L) :
    MultiplicativeLattice.jacobsonRadical L = iso (OrderDual.toDual ⟨fun _ ↦ 1, hm⟩) := by
  let ones : Set.Iic m := ⟨fun _ ↦ 1, hm⟩
  rw [MultiplicativeLattice.jacobsonRadical_def]
  refine le_antisymm ?_ (le_sInf fun M hM ↦ ?_)
  · obtain ⟨e, he⟩ : ∃ e : Set.Iic m, iso (OrderDual.toDual e) =
        sInf {M : L | MultiplicativeLattice.IsMaximal M} :=
      ⟨OrderDual.ofDual (iso.symm _), iso.apply_symm_apply _⟩
    rw [← he, iso.le_iff_le]; change ones ≤ e; intro i
    have hu_max : MultiplicativeLattice.IsMaximal (iso (OrderDual.toDual (singleUnit hm i))) := by
      rw [MultiplicativeLattice.isMaximal_iff_isCoatom, OrderIso.isCoatom_iff,
        isCoatom_toDual_iic_iff hm]; exact ⟨i, rfl⟩
    simpa [ones, singleUnit] using (iso.le_iff_le.mp (he ▸ sInf_le hu_max) : singleUnit hm i ≤ e) i
  · obtain ⟨e, rfl⟩ : ∃ e : Set.Iic m, iso (OrderDual.toDual e) = M :=
      ⟨OrderDual.ofDual (iso.symm M), iso.apply_symm_apply M⟩
    change MultiplicativeLattice.IsMaximal (iso (OrderDual.toDual e)) at hM
    rw [MultiplicativeLattice.isMaximal_iff_isCoatom, OrderIso.isCoatom_iff,
      isCoatom_toDual_iic_iff hm] at hM
    obtain ⟨i, rfl⟩ := hM; rw [iso.le_iff_le]; change singleUnit hm i ≤ ones
    intro r; change (if r = i then 1 else 0) ≤ 1; split_ifs <;> simp

/-! ### Ideals of Quotient Rings of a Principal Ideal Domain -/

private lemma dvd_prime_pow_mul_of_pid {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {p y : R} (hp : Prime p) :
    ∀ (n : ℕ) {d : R}, d ∣ p ^ n * y → ∃ r ≤ n, ∃ d' : R, d = p ^ r * d' ∧ d' ∣ y
  | 0, d, hd => ⟨0, le_rfl, d, by simp, by simpa using hd⟩
  | n + 1, d, hd => by
    rw [pow_succ', mul_assoc] at hd
    by_cases hpd : p ∣ d
    · obtain ⟨d₁, rfl⟩ := hpd
      obtain ⟨r, hr, d', rfl, hd'⟩ :=
        dvd_prime_pow_mul_of_pid hp n ((mul_dvd_mul_iff_left hp.ne_zero).mp hd)
      exact ⟨r + 1, Nat.succ_le_succ hr, d', by rw [pow_succ', mul_assoc], hd'⟩
    · have hmax := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
      have hnot_le : ¬ Ideal.span ({d} : Set R) ≤ Ideal.span ({p} : Set R) := by
        rwa [Ideal.span_singleton_le_span_singleton]
      have hsup : Ideal.span ({d} : Set R) ⊔ Ideal.span ({p} : Set R) = ⊤ := by
        by_contra hne
        exact hnot_le (le_sup_left.trans (hmax.eq_of_le hne le_sup_right).symm.le)
      have hcop : IsCoprime d p :=
        (Ideal.isCoprime_span_singleton_iff d p).mp (Ideal.isCoprime_iff_sup_eq.mpr hsup)
      obtain ⟨r, hr, d', rfl, hdy⟩ := dvd_prime_pow_mul_of_pid hp n (hcop.dvd_of_dvd_mul_left hd)
      exact ⟨r, Nat.le_succ_of_le hr, d', rfl, hdy⟩

private lemma exists_exponents_of_dvd_finset_prod {R ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (s : Finset ι) {p : ι → R} {m : ι → ℕ}
    (hp : ∀ i ∈ s, Prime (p i)) {d : R} (hd : d ∣ ∏ i ∈ s, p i ^ m i) :
    ∃ e : ι → ℕ, (∀ i ∈ s, e i ≤ m i) ∧ Associated d (∏ i ∈ s, p i ^ e i) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, isUnit_iff_dvd_one.symm] at hd
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _),
      by simpa using associated_one_iff_isUnit.mpr hd⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    obtain ⟨r, hr, d', rfl, hd'⟩ :=
      dvd_prime_pow_mul_of_pid (hp a (Finset.mem_insert_self a s)) (m a) hd
    obtain ⟨e, he, hassoc⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)) hd'
    refine ⟨Function.update e a r, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using hr
      · have hia : i ≠ a := fun h ↦ ha (h ▸ his); simpa [hia] using he i his
    · rw [Finset.prod_insert ha, Function.update_self]
      have hprod : (∏ x ∈ s, p x ^ Function.update e a r x) = ∏ x ∈ s, p x ^ e x :=
        Finset.prod_congr rfl fun x hx ↦ by
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx); simp [hxa]
      exact hprod ▸ Associated.mul_left (p a ^ r) hassoc

private lemma prod_prime_pow_dvd_iff_le {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    {p : Fin k → R} (hp : ∀ i, Prime (p i))
    (hassoc : Pairwise fun i j ↦ ¬ Associated (p i) (p j)) (e₁ e₂ : Fin k → ℕ) :
    (∏ i, p i ^ e₁ i) ∣ (∏ i, p i ^ e₂ i) ↔ ∀ i, e₁ i ≤ e₂ i := by
  refine ⟨fun hdvd i ↦ ?_, fun hle ↦ Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
    pow_dvd_pow (p i) (hle i)⟩
  by_contra hlt; push Not at hlt
  have hsplit₁ := (Finset.mul_prod_erase Finset.univ (fun r ↦ p r ^ e₁ r) (Finset.mem_univ i)).symm
  have hsplit₂ := (Finset.mul_prod_erase Finset.univ (fun r ↦ p r ^ e₂ r) (Finset.mem_univ i)).symm
  have hp_dvd : p i ^ (e₂ i + 1) ∣ ∏ r, p r ^ e₂ r :=
    (pow_dvd_pow (p i) hlt).trans ((hsplit₁ ▸ dvd_mul_right _ _).trans hdvd)
  rw [hsplit₂, pow_succ] at hp_dvd
  have hp_erase : p i ∣ ∏ r ∈ Finset.univ.erase i, p r ^ e₂ r :=
    (mul_dvd_mul_iff_left (pow_ne_zero (e₂ i) (hp i).ne_zero)).mp hp_dvd
  obtain ⟨j, hj_mem, hpj_pow⟩ := (hp i).exists_mem_finset_dvd hp_erase
  exact hassoc (Finset.ne_of_mem_erase hj_mem).symm
    ((hp i).irreducible.associated_of_dvd (hp j).irreducible ((hp i).dvd_of_dvd_pow hpj_pow))

private lemma comap_mk_span_singleton {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    Ideal.comap (Ideal.Quotient.mk I) (Ideal.span {Ideal.Quotient.mk I x}) =
      Ideal.span ({x} : Set R) ⊔ I := by
  have hmap : Ideal.span {Ideal.Quotient.mk I x} =
      Ideal.map (Ideal.Quotient.mk I) (Ideal.span ({x} : Set R)) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

/-- Every principal ideal `(mk l)` of $R / (a)$ for a PID $R$ with $a \sim \prod_i p_i^{m_i}$ is
generated by the residue of $\prod_i p_i^{m'_i}$ for exponents $m'_i \le m_i$. -/
theorem exists_exponents_span_quotient_pid {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k : ℕ} {p : Fin k → R} (hp : ∀ i, Prime (p i)) {m : Fin k → ℕ}
    {a : R} (ha : Associated a (∏ i, p i ^ m i)) (l : R) :
    ∃ m' : Fin k → ℕ, (∀ i, m' i ≤ m i) ∧
      Ideal.span {Ideal.Quotient.mk (Ideal.span ({a} : Set R)) l} =
        Ideal.span {Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (∏ i, p i ^ m' i)} := by
  let I : Ideal R := Ideal.span ({a} : Set R)
  let J : Ideal R := Ideal.span ({l} : Set R) ⊔ I
  let d : R := Submodule.IsPrincipal.generator J
  have hd_span : Ideal.span ({d} : Set R) = J := Submodule.IsPrincipal.span_singleton_generator J
  have hd_dvd_a : d ∣ a := Ideal.span_singleton_le_span_singleton.mp (hd_span ▸ le_sup_right)
  obtain ⟨m', hm', hassoc⟩ :=
    exists_exponents_of_dvd_finset_prod Finset.univ (fun i _ ↦ hp i) (hd_dvd_a.trans ha.dvd)
  refine ⟨m', fun i ↦ hm' i (Finset.mem_univ i), ?_⟩
  have hcomap : Ideal.comap (Ideal.Quotient.mk I) (Ideal.span {Ideal.Quotient.mk I l}) =
      Ideal.comap (Ideal.Quotient.mk I)
        (Ideal.span {Ideal.Quotient.mk I (∏ i, p i ^ m' i)}) := by
    rw [comap_mk_span_singleton, comap_mk_span_singleton,
      ← Ideal.span_singleton_eq_span_singleton.mpr hassoc, hd_span, sup_assoc, sup_idem]
  have hmap := congrArg (Ideal.map (Ideal.Quotient.mk I)) hcomap
  rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap

/-- Canonical order isomorphism `(Set.Iic m)ᵒᵈ ≃o Ideal (R ⧸ Ideal.span {a})` between bounded
exponent tuples `(m'_1, ..., m'_k) ≤ (m_1, ..., m_k)` (ordered dually by divisibility) and ideals
of the quotient ring $R / (a)$ of a PID $R$. -/
noncomputable def quotientPIDIdealOrderIso {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k : ℕ} {p : Fin k → R} (hp : ∀ i, Prime (p i))
    (hassoc : Pairwise fun i j ↦ ¬ Associated (p i) (p j)) {m : Fin k → ℕ} {a : R}
    (ha : Associated a (∏ i, p i ^ m i)) :
    (Set.Iic m)ᵒᵈ ≃o Ideal (R ⧸ Ideal.span ({a} : Set R)) :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun e ↦
        let r := Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (∏ i, p i ^ (OrderDual.ofDual e).1 i)
        Ideal.span {r})
      (fun e₁ e₂ ↦ by
        let I : Ideal R := Ideal.span ({a} : Set R)
        let b₁ : R := ∏ i, p i ^ (OrderDual.ofDual e₁).1 i
        let b₂ : R := ∏ i, p i ^ (OrderDual.ofDual e₂).1 i
        have hI₁ : I ≤ Ideal.span ({b₁} : Set R) := Ideal.span_singleton_le_span_singleton.mpr
          ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
            pow_dvd_pow (p i) ((OrderDual.ofDual e₁).2 i)).trans ha.symm.dvd)
        have hI₂ : I ≤ Ideal.span ({b₂} : Set R) := Ideal.span_singleton_le_span_singleton.mpr
          ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
            pow_dvd_pow (p i) ((OrderDual.ofDual e₂).2 i)).trans ha.symm.dvd)
        refine ⟨fun hle ↦ ?_, fun hle ↦ Ideal.span_singleton_le_span_singleton.mpr
          (map_dvd (Ideal.Quotient.mk I) ((prod_prime_pow_dvd_iff_le hp hassoc _ _).mpr hle))⟩
        have hcomap := Ideal.comap_mono (f := Ideal.Quotient.mk I) hle
        change Ideal.comap (Ideal.Quotient.mk I) (Ideal.span {Ideal.Quotient.mk I b₁}) ≤
          Ideal.comap (Ideal.Quotient.mk I) (Ideal.span {Ideal.Quotient.mk I b₂}) at hcomap
        rw [comap_mk_span_singleton, comap_mk_span_singleton, sup_eq_left.mpr hI₁,
          sup_eq_left.mpr hI₂, Ideal.span_singleton_le_span_singleton] at hcomap
        exact (prod_prime_pow_dvd_iff_le hp hassoc _ _).mp hcomap))
    (fun J ↦ by
      let I : Ideal R := Ideal.span ({a} : Set R)
      let K : Ideal R := Ideal.comap (Ideal.Quotient.mk I) J
      have hJ : J = Ideal.span {Ideal.Quotient.mk I (Submodule.IsPrincipal.generator K)} := by
        have hmap := congrArg (Ideal.map (Ideal.Quotient.mk I))
          (Submodule.IsPrincipal.span_singleton_generator K)
        rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.map_span,
          Set.image_singleton, eq_comm] at hmap
      obtain ⟨m', hm', hspan⟩ := exists_exponents_span_quotient_pid hp ha _
      exact ⟨OrderDual.toDual ⟨m', hm'⟩, (hJ.trans hspan).symm⟩)

@[simp]
lemma quotientPIDIdealOrderIso_apply {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k : ℕ} {p : Fin k → R} (hp : ∀ i, Prime (p i))
    (hassoc : Pairwise fun i j ↦ ¬ Associated (p i) (p j)) {m : Fin k → ℕ} {a : R}
    (ha : Associated a (∏ i, p i ^ m i)) (e : Set.Iic m) :
    quotientPIDIdealOrderIso hp hassoc ha (OrderDual.toDual e) =
      Ideal.span {Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (∏ i, p i ^ e.1 i)} := by rfl

/-- Characterization of essential ideals in $R / (a)$ for a principal ideal domain $R$: for
$a \sim \prod_{i=1}^k p_i^{m_i}$ with $m_i > 0$ and $m'_i \le m_i$, the ideal generated by the
residue of $\prod_{i=1}^k p_i^{m'_i}$ is essential if and only if $m'_i < m_i$ for all $i$. -/
theorem isEssentialElement_span_quotient_pid_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k : ℕ} {p : Fin k → R} (hp : ∀ i, Prime (p i))
    (hassoc : Pairwise fun i j ↦ ¬ Associated (p i) (p j)) {m m' : Fin k → ℕ}
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) {a : R} (ha : Associated a (∏ i, p i ^ m i)) :
    IsEssentialElement
        (Ideal.span {Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (∏ i, p i ^ m' i)}) ↔
      ∀ i : Fin k, m' i < m i := by
  rw [← quotientPIDIdealOrderIso_apply hp hassoc ha ⟨m', hm'⟩, OrderIso.isEssentialElement_iff,
    isEssentialElement_toDual_iic_iff hm]

/-- Characterization of $\mu$-elements in the quantale of ideals of $R / (a)$ for a principal
ideal domain $R$: for $a \sim \prod_{i=1}^k p_i^{m_i}$ with $m_i > 0$ and $m'_i \le m_i$, the
ideal generated by the residue of $\prod_{i=1}^k p_i^{m'_i}$ is a $\mu$-element if and only if
there do not exist $i, j, s$ with $i \neq j$, $m'_i < m_i$, $m'_j < m_j$, and $m'_s = m_s$. -/
theorem isMuElement_span_quotient_pid_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k : ℕ} {p : Fin k → R} (hp : ∀ i, Prime (p i))
    (hassoc : Pairwise fun i j ↦ ¬ Associated (p i) (p j)) {m m' : Fin k → ℕ}
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) {a : R} (ha : Associated a (∏ i, p i ^ m i)) :
    IsMuElement
        (Ideal.span {Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (∏ i, p i ^ m' i)}) ↔
      ¬ ∃ i j s : Fin k, i ≠ j ∧ m' i < m i ∧ m' j < m j ∧ m' s = m s := by
  rw [← quotientPIDIdealOrderIso_apply hp hassoc ha ⟨m', hm'⟩, OrderIso.isMuElement_iff,
    isMuElement_toDual_iic_iff hm]

/-! ### Ideals of $\mathbb{Z}_n$ (`ZMod n`) -/

/-- Every integer $n \ge 2$ admits a prime-power factorization $n = \prod_{i=1}^k p_i^{m_i}$ with
$k \ge 1$, pairwise distinct primes $p_i$, and positive exponents $m_i > 0$. -/
theorem exists_prime_pow_factorization_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ (k : ℕ) (_ : 0 < k) (p m : Fin k → ℕ),
      (∀ i, Nat.Prime (p i)) ∧ Function.Injective p ∧ (∀ i, 0 < m i) ∧
        n = ∏ i, p i ^ m i := by
  let s := n.primeFactors
  let eqv : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega)),
    fun i ↦ (eqv i).1, fun i ↦ n.factorization (eqv i).1,
    fun i ↦ (Nat.mem_primeFactors.mp (eqv i).2).1,
    fun i j hij ↦ eqv.injective (Subtype.ext hij), fun i ↦ ?_, ?_⟩
  · obtain ⟨hprime, hdvd, hne⟩ := Nat.mem_primeFactors.mp (eqv i).2
    exact hprime.factorization_pos_of_dvd hne hdvd
  · rw [eqv.prod_comp (fun q : s ↦ q.1 ^ n.factorization q.1),
      s.prod_coe_sort (fun q ↦ q ^ n.factorization q)]
    exact (Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)).symm

/-- In `Ideal (ZMod n)`, the principal ideal generated by `(l : ZMod n)` coincides with the
principal ideal generated by `((Nat.gcd l n : ℕ) : ZMod n)`. -/
theorem span_natCast_gcd_zmod (n l : ℕ) :
    Ideal.span {(l : ZMod n)} = Ideal.span {((Nat.gcd l n : ℕ) : ZMod n)} := by
  refine le_antisymm
    (Ideal.span_singleton_le_span_singleton.mpr
      (map_dvd (Nat.castRingHom (ZMod n)) (Nat.gcd_dvd_left l n))) ?_
  refine Ideal.span_singleton_le_span_singleton.mpr ⟨(Nat.gcdA l n : ZMod n), ?_⟩
  have hbez := congrArg (Int.castRingHom (ZMod n)) (Nat.gcd_eq_gcd_ab l n)
  simpa [ZMod.natCast_self] using hbez

/-- For nonzero $n$, every principal ideal `(x)` of `ZMod n` coincides with the principal ideal
generated by `Nat.gcd x.val n`. -/
theorem span_singleton_zmod_eq_span_gcd {n : ℕ} [NeZero n] (x : ZMod n) :
    Ideal.span {x} = Ideal.span {((Nat.gcd x.val n : ℕ) : ZMod n)} := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact span_natCast_gcd_zmod n x.val

private lemma idealOrderIso_zmod_span_nat (n r : ℕ) :
    (Int.quotientSpanNatEquivZMod n).idealComapOrderIso.symm
        (Ideal.span {Ideal.Quotient.mk (Ideal.span {(n : ℤ)}) (r : ℤ)}) =
      Ideal.span {(r : ZMod n)} := by
  rw [RingEquiv.idealComapOrderIso_symm_apply, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun z : ZMod n ↦ Ideal.span {z})
    ((RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_Quotient_mk n) (r : ℤ)).trans
      (Int.cast_natCast r))

private lemma pairwise_not_associated_intCast {k : ℕ} {p : Fin k → ℕ}
    (hinj : Function.Injective p) : Pairwise fun i j ↦ ¬ Associated (p i : ℤ) (p j : ℤ) :=
  fun _ _ hij hassoc ↦ by
    have h := Int.associated_iff_natAbs.mp hassoc
    simp only [Int.natAbs_natCast] at h; exact hij (hinj h)

private noncomputable def zmodIdealOrderIso {n k : ℕ} {p m : Fin k → ℕ}
    (hn : n = ∏ i, p i ^ m i) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    (Set.Iic m)ᵒᵈ ≃o Ideal (ZMod n) :=
  (quotientPIDIdealOrderIso (fun i ↦ Nat.prime_iff_prime_int.mp (hp i))
    (pairwise_not_associated_intCast hinj)
    (Associated.of_eq (by rw [hn]; push_cast; rfl))).trans
    (Int.quotientSpanNatEquivZMod n).idealComapOrderIso.symm

private lemma zmodIdealOrderIso_apply {n k : ℕ} {p m : Fin k → ℕ} (hn : n = ∏ i, p i ^ m i)
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) (e : Set.Iic m) :
    zmodIdealOrderIso hn hp hinj (OrderDual.toDual e) =
      Ideal.span {((∏ i, p i ^ e.1 i : ℕ) : ZMod n)} := by
  rw [zmodIdealOrderIso, OrderIso.trans_apply, quotientPIDIdealOrderIso_apply]
  have hcast : (∏ i, (p i : ℤ) ^ e.1 i) = ((∏ i, p i ^ e.1 i : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, idealOrderIso_zmod_span_nat]

/-- Every principal ideal `(l)` in `Ideal (ZMod n)` ($n = \prod_i p_i^{m_i}$) is generated by
$\prod_i p_i^{m'_i}$ for exponents $m'_i \le m_i$. -/
theorem exists_exponents_span_zmod {n k : ℕ} {p m : Fin k → ℕ} (hn : n = ∏ i, p i ^ m i)
    (hp : ∀ i, Nat.Prime (p i)) (l : ℕ) :
    ∃ m' : Fin k → ℕ, (∀ i, m' i ≤ m i) ∧
      Ideal.span {(l : ZMod n)} = Ideal.span {((∏ i, p i ^ m' i : ℕ) : ZMod n)} := by
  have ha : Associated (n : ℤ) (∏ i, (p i : ℤ) ^ m i) :=
    Associated.of_eq (by rw [hn]; push_cast; rfl)
  obtain ⟨m', hm', hspan⟩ :=
    exists_exponents_span_quotient_pid (fun i ↦ Nat.prime_iff_prime_int.mp (hp i)) ha (l : ℤ)
  refine ⟨m', hm', ?_⟩
  have hmap := congrArg (Int.quotientSpanNatEquivZMod n).idealComapOrderIso.symm hspan
  have hcast : (∏ i, (p i : ℤ) ^ m' i) = ((∏ i, p i ^ m' i : ℕ) : ℤ) := by push_cast; rfl
  rwa [idealOrderIso_zmod_span_nat, hcast, idealOrderIso_zmod_span_nat] at hmap

/-- Characterization of essential ideals in `Ideal (ZMod n)`: for $n = \prod_{i=1}^k p_i^{m_i}$
with distinct primes $p_i$, $m_i > 0$, and $m'_i \le m_i$, the ideal $(\prod_{i=1}^k p_i^{m'_i})$
is essential if and only if $m'_i < m_i$ for all $i$. -/
theorem isEssentialElement_span_zmod_iff {n k : ℕ} {p m m' : Fin k → ℕ}
    (hn : n = ∏ i, p i ^ m i) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) :
    IsEssentialElement (Ideal.span {((∏ i, p i ^ m' i : ℕ) : ZMod n)}) ↔
      ∀ i : Fin k, m' i < m i := by
  rw [← zmodIdealOrderIso_apply hn hp hinj ⟨m', hm'⟩, OrderIso.isEssentialElement_iff,
    isEssentialElement_toDual_iic_iff hm]

/-- Characterization of irreducible ideals in `Ideal (ZMod n)`: for $n = \prod_{i=1}^k p_i^{m_i}$
with distinct primes $p_i$ and $m'_i \le m_i$, the ideal $(\prod_{i=1}^k p_i^{m'_i})$ is
irreducible if and only if at most one index $i$ satisfies $m'_i < m_i$. -/
theorem isIrreducibleElement_span_zmod_iff {n k : ℕ} {p m m' : Fin k → ℕ}
    (hn : n = ∏ i, p i ^ m i) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hm' : ∀ i, m' i ≤ m i) :
    IsIrreducibleElement (Ideal.span {((∏ i, p i ^ m' i : ℕ) : ZMod n)}) ↔
      ¬ ∃ i j : Fin k, i ≠ j ∧ m' i < m i ∧ m' j < m j := by
  rw [← zmodIdealOrderIso_apply hn hp hinj ⟨m', hm'⟩, orderIso_isIrreducibleElement_iff,
    isIrreducibleElement_toDual_iic_iff]

/-- Characterization of $\mu$-elements in `Ideal (ZMod n)`: for $n = \prod_{i=1}^k p_i^{m_i}$
with distinct primes $p_i$, $m_i > 0$, and $m'_i \le m_i$, the ideal $(\prod_{i=1}^k p_i^{m'_i})$
is a $\mu$-element if and only if there do not exist $i, j, s$ with $i \neq j$, $m'_i < m_i$,
$m'_j < m_j$, and $m'_s = m_s$. -/
theorem isMuElement_span_zmod_iff {n k : ℕ} {p m m' : Fin k → ℕ}
    (hn : n = ∏ i, p i ^ m i) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hm : ∀ i, 0 < m i) (hm' : ∀ i, m' i ≤ m i) :
    IsMuElement (Ideal.span {((∏ i, p i ^ m' i : ℕ) : ZMod n)}) ↔
      ¬ ∃ i j s : Fin k, i ≠ j ∧ m' i < m i ∧ m' j < m j ∧ m' s = m s := by
  rw [← zmodIdealOrderIso_apply hn hp hinj ⟨m', hm'⟩, OrderIso.isMuElement_iff,
    isMuElement_toDual_iic_iff hm]

private lemma isMaximal_span_zmod_prime {n k : ℕ} {p m : Fin k → ℕ}
    (hn : n = ∏ i, p i ^ m i) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hm : ∀ i, 0 < m i) (i : Fin k) : (Ideal.span {((p i : ℕ) : ZMod n)}).IsMaximal := by
  let u := singleUnit hm i
  have hprod : (∏ r, p r ^ u.1 r) = p i := by
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ p r ^ u.1 r) (Finset.mem_univ i)]
    have herase : (∏ r ∈ Finset.univ.erase i, p r ^ u.1 r) = 1 := Finset.prod_eq_one fun r hr ↦ by
      have hri : r ≠ i := Finset.ne_of_mem_erase hr; simp [u, singleUnit, hri]
    rw [herase, mul_one]; simp [u, singleUnit]
  rw [← Ideal.multiplicativeLatticeIsMaximal_iff, MultiplicativeLattice.isMaximal_iff_isCoatom,
    ← hprod, ← zmodIdealOrderIso_apply hn hp hinj u, OrderIso.isCoatom_iff,
    isCoatom_toDual_iic_iff hm]
  exact ⟨i, rfl⟩

private lemma jacobsonRadical_ideal_zmod {n k : ℕ} {p m : Fin k → ℕ}
    (hn : n = ∏ i, p i ^ m i) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hm : ∀ i, 0 < m i) :
    MultiplicativeLattice.jacobsonRadical (Ideal (ZMod n)) =
      Ideal.span {((∏ i, p i : ℕ) : ZMod n)} := by
  rw [jacobsonRadical_of_iic_orderIso hm (zmodIdealOrderIso hn hp hinj), zmodIdealOrderIso_apply]
  simp

/-! ### Concrete Examples -/

private lemma primes_235 : (∀ i : Fin 3, Nat.Prime (![2, 3, 5] i)) ∧
    Function.Injective (![2, 3, 5] : Fin 3 → ℕ) :=
  ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma isMuElement_zmod235_iff (n r : ℕ) (m m' : Fin 3 → ℕ)
    (hn : n = 2 ^ m 0 * 3 ^ m 1 * 5 ^ m 2 := by norm_num)
    (hm : ∀ i, 0 < m i := by intro i; fin_cases i <;> decide)
    (hm' : ∀ i, m' i ≤ m i := by intro i; fin_cases i <;> decide)
    (hr : r = 2 ^ m' 0 * 3 ^ m' 1 * 5 ^ m' 2 := by norm_num) :
    IsMuElement (Ideal.span {((r : ℕ) : ZMod n)}) ↔
      ¬ ∃ i j s : Fin 3, i ≠ j ∧ m' i < m i ∧ m' j < m j ∧ m' s = m s := by
  have hr' : r = ∏ i : Fin 3, ![2, 3, 5] i ^ m' i := by rw [Fin.prod_univ_three]; exact hr
  rw [hr']
  exact isMuElement_span_zmod_iff (by rw [Fin.prod_univ_three]; exact hn) primes_235.1 primes_235.2
    hm hm'

/-- In `Ideal (ZMod 900)`, `(6)` is a $\mu$-element. -/
theorem isMuElement_span_six_zmod900 : IsMuElement (Ideal.span {(6 : ZMod 900)}) := by
  rw [show (6 : ZMod 900) = ((6 : ℕ) : ZMod 900) from rfl,
    isMuElement_zmod235_iff 900 6 ![2, 2, 2] ![1, 1, 0]]
  rintro ⟨_, _, s, _, _, _, hs⟩; fin_cases s <;> simp at hs

/-- In `Ideal (ZMod 900)`, `(10)` is a $\mu$-element. -/
theorem isMuElement_span_ten_zmod900 : IsMuElement (Ideal.span {(10 : ZMod 900)}) := by
  rw [show (10 : ZMod 900) = ((10 : ℕ) : ZMod 900) from rfl,
    isMuElement_zmod235_iff 900 10 ![2, 2, 2] ![1, 0, 1]]
  rintro ⟨_, _, s, _, _, _, hs⟩; fin_cases s <;> simp at hs

/-- In `Ideal (ZMod 900)`, the product `(6) * (10)` equals `(60)`. -/
theorem span_six_mul_span_ten_zmod900 :
    Ideal.span {(6 : ZMod 900)} * Ideal.span {(10 : ZMod 900)} = Ideal.span {(60 : ZMod 900)} := by
  rw [Ideal.span_singleton_mul_span_singleton]; norm_num

/-- In `Ideal (ZMod 900)`, `(60)` is not a $\mu$-element. -/
theorem not_isMuElement_span_sixty_zmod900 : ¬ IsMuElement (Ideal.span {(60 : ZMod 900)}) := by
  rw [show (60 : ZMod 900) = ((60 : ℕ) : ZMod 900) from rfl,
    isMuElement_zmod235_iff 900 60 ![2, 2, 2] ![2, 1, 1], not_not]
  exact ⟨1, 2, 0, by decide, by decide, by decide, rfl⟩

/-- In `Ideal (ZMod 900)`, `(6)` and `(10)` are $\mu$-elements whose product `(6) * (10) = (60)`
is not a $\mu$-element. -/
theorem not_isMuElement_mul_zmod900 :
    IsMuElement (Ideal.span {(6 : ZMod 900)}) ∧ IsMuElement (Ideal.span {(10 : ZMod 900)}) ∧
      ¬ IsMuElement (Ideal.span {(6 : ZMod 900)} * Ideal.span {(10 : ZMod 900)}) :=
  ⟨isMuElement_span_six_zmod900, isMuElement_span_ten_zmod900,
    span_six_mul_span_ten_zmod900.symm ▸ not_isMuElement_span_sixty_zmod900⟩

/-- In `Ideal (ZMod 180)`, the ideal `(5)` is maximal. -/
theorem isMaximal_span_five_zmod180 : (Ideal.span {(5 : ZMod 180)}).IsMaximal :=
  isMaximal_span_zmod_prime (p := ![2, 3, 5]) (m := ![2, 2, 1])
    (by rw [Fin.prod_univ_three]; norm_num) primes_235.1 primes_235.2
    (fun i ↦ by fin_cases i <;> decide) 2

/-- In the multiplicative lattice `Ideal (ZMod 180)`, `(5)` is a maximal element. -/
theorem multiplicativeLatticeIsMaximal_span_five_zmod180 :
    MultiplicativeLattice.IsMaximal (Ideal.span {(5 : ZMod 180)}) :=
  (Ideal.multiplicativeLatticeIsMaximal_iff _).mpr isMaximal_span_five_zmod180

/-- In `Ideal (ZMod 180)`, the maximal ideal `(5)` is not a $\mu$-element. -/
theorem not_isMuElement_span_five_zmod180 : ¬ IsMuElement (Ideal.span {(5 : ZMod 180)}) := by
  rw [show (5 : ZMod 180) = ((5 : ℕ) : ZMod 180) from rfl,
    isMuElement_zmod235_iff 180 5 ![2, 2, 1] ![0, 0, 1], not_not]
  exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩

/-- The Jacobson radical of `Ideal (ZMod 180)` equals `(2) * (3) * (5) = (30)`. -/
theorem jacobsonRadical_ideal_zmod180 :
    MultiplicativeLattice.jacobsonRadical (Ideal (ZMod 180)) = Ideal.span {(30 : ZMod 180)} ∧
      Ideal.span {(2 : ZMod 180)} * Ideal.span {(3 : ZMod 180)} * Ideal.span {(5 : ZMod 180)} =
        Ideal.span {(30 : ZMod 180)} := by
  refine ⟨?_, by rw [Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton]; norm_num⟩
  rw [jacobsonRadical_ideal_zmod (p := ![2, 3, 5]) (m := ![2, 2, 1])
    (by rw [Fin.prod_univ_three]; norm_num) primes_235.1 primes_235.2
    (fun i ↦ by fin_cases i <;> decide), Fin.prod_univ_three]
  norm_num

/-- In `Ideal (ZMod 180)`, the Jacobson radical `(30)` is not a $\mu$-element. -/
theorem not_isMuElement_span_thirty_zmod180 : ¬ IsMuElement (Ideal.span {(30 : ZMod 180)}) := by
  rw [show (30 : ZMod 180) = ((30 : ℕ) : ZMod 180) from rfl,
    isMuElement_zmod235_iff 180 30 ![2, 2, 1] ![1, 1, 1], not_not]
  exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩

section RealPolyQuotient

open Polynomial

private noncomputable abbrev polyQuarticIdeal : Ideal (Polynomial ℝ) :=
  Ideal.span {X ^ 2 * (X + 1) * (X + 2)}

private lemma polyMu_iff (g : Polynomial ℝ) (m' : Fin 3 → ℕ)
    (hm' : ∀ i, m' i ≤ (![2, 1, 1] : Fin 3 → ℕ) i := by intro i; fin_cases i <;> decide)
    (hg : g = X ^ m' 0 * (X + 1) ^ m' 1 * (X + 2) ^ m' 2 := by simp) :
    IsMuElement (Ideal.span {Ideal.Quotient.mk polyQuarticIdeal g}) ↔
      ¬ ∃ i j s : Fin 3, i ≠ j ∧ m' i < (![2, 1, 1] : Fin 3 → ℕ) i ∧
        m' j < (![2, 1, 1] : Fin 3 → ℕ) j ∧ m' s = (![2, 1, 1] : Fin 3 → ℕ) s := by
  have hp : ∀ i : Fin 3, Prime ((![X, X + 1, X + 2] : Fin 3 → Polynomial ℝ) i) := fun i ↦ by
    fin_cases i
    · exact prime_X
    · simpa [sub_neg_eq_add] using prime_X_sub_C (-1 : ℝ)
    · simpa [sub_neg_eq_add, map_ofNat] using prime_X_sub_C (-2 : ℝ)
  have hmonic : ∀ i : Fin 3, ((![X, X + 1, X + 2] : Fin 3 → Polynomial ℝ) i).Monic := fun i ↦ by
    fin_cases i
    · exact monic_X
    · simpa using monic_X_add_C (1 : ℝ)
    · simpa [map_ofNat] using monic_X_add_C (2 : ℝ)
  have hassoc : Pairwise fun i j ↦
      ¬ Associated ((![X, X + 1, X + 2] : Fin 3 → Polynomial ℝ) i)
        ((![X, X + 1, X + 2] : Fin 3 → Polynomial ℝ) j) := fun i j hij ha ↦ by
    have heq := congrArg (eval 0) (eq_of_monic_of_associated (hmonic i) (hmonic j) ha)
    fin_cases i <;> fin_cases j <;> simp at hij heq
  have ha : Associated (X ^ 2 * (X + 1) * (X + 2) : Polynomial ℝ)
      (∏ i : Fin 3, (![X, X + 1, X + 2] : Fin 3 → Polynomial ℝ) i ^ (![2, 1, 1] : Fin 3 → ℕ) i) :=
    Associated.of_eq (by simp [Fin.prod_univ_three])
  have hg' : g = ∏ i : Fin 3, (![X, X + 1, X + 2] : Fin 3 → Polynomial ℝ) i ^ m' i := by
    rw [hg, Fin.prod_univ_three]; simp [mul_assoc]
  rw [hg']
  exact isMuElement_span_quotient_pid_iff hp hassoc (fun i ↦ by fin_cases i <;> decide) hm' ha

/-- In the quantale of ideals of $\mathbb{R}[X] / (X^2(X + 1)(X + 2))$, the seven ideals generated
by `0`, `X`, `X^2 * (X + 1)`, `X^2 * (X + 2)`, `(X + 1) * (X + 2)`, `X * (X + 1) * (X + 2)`, and
`1` (the whole ring) are $\mu$-elements. -/
theorem isMuElement_span_poly_quotient :
    let I : Ideal (Polynomial ℝ) := Ideal.span {X ^ 2 * (X + 1) * (X + 2)}
    let mk := Ideal.Quotient.mk I
    IsMuElement (Ideal.span {(0 : Polynomial ℝ ⧸ I)}) ∧
      IsMuElement (Ideal.span {mk X}) ∧ IsMuElement (Ideal.span {mk (X ^ 2 * (X + 1))}) ∧
      IsMuElement (Ideal.span {mk (X ^ 2 * (X + 2))}) ∧
      IsMuElement (Ideal.span {mk ((X + 1) * (X + 2))}) ∧
      IsMuElement (Ideal.span {mk (X * (X + 1) * (X + 2))}) ∧
      IsMuElement (⊤ : Ideal (Polynomial ℝ ⧸ I)) := by
  intro I mk; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : Polynomial ℝ ⧸ I) = mk (X ^ 2 * (X + 1) * (X + 2)) from
      ((Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)).symm,
      polyMu_iff _ ![2, 1, 1]]
    rintro ⟨i, _, _, _, hi, _, _⟩; fin_cases i <;> simp at hi
  · rw [polyMu_iff _ ![1, 0, 0]]; rintro ⟨_, _, s, _, _, _, hs⟩; fin_cases s <;> simp at hs
  · rw [polyMu_iff _ ![2, 1, 0]]
    rintro ⟨i, j, _, hij, hi, hj, _⟩; fin_cases i <;> fin_cases j <;> simp at hij hi hj
  · rw [polyMu_iff _ ![2, 0, 1]]
    rintro ⟨i, j, _, hij, hi, hj, _⟩; fin_cases i <;> fin_cases j <;> simp at hij hi hj
  · rw [polyMu_iff _ ![0, 1, 1]]
    rintro ⟨i, j, _, hij, hi, hj, _⟩; fin_cases i <;> fin_cases j <;> simp at hij hi hj
  · rw [polyMu_iff _ ![1, 1, 1]]
    rintro ⟨i, j, _, hij, hi, hj, _⟩; fin_cases i <;> fin_cases j <;> simp at hij hi hj
  · rw [← Ideal.span_singleton_one, ← map_one mk, polyMu_iff _ ![0, 0, 0]]
    rintro ⟨_, _, s, _, _, _, hs⟩; fin_cases s <;> simp at hs

/-- In the quantale of ideals of $\mathbb{R}[X] / (X^2(X + 1)(X + 2))$, the five ideals generated
by `X^2`, `X + 1`, `X + 2`, `X * (X + 1)`, and `X * (X + 2)` are not $\mu$-elements. -/
theorem not_isMuElement_span_poly_quotient :
    let I : Ideal (Polynomial ℝ) := Ideal.span {X ^ 2 * (X + 1) * (X + 2)}
    let mk := Ideal.Quotient.mk I
    ¬ IsMuElement (Ideal.span {mk (X ^ 2)}) ∧ ¬ IsMuElement (Ideal.span {mk (X + 1)}) ∧
      ¬ IsMuElement (Ideal.span {mk (X + 2)}) ∧ ¬ IsMuElement (Ideal.span {mk (X * (X + 1))}) ∧
      ¬ IsMuElement (Ideal.span {mk (X * (X + 2))}) := by
  intro I mk; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [polyMu_iff _ ![2, 0, 0], not_not]; exact ⟨1, 2, 0, by decide, by decide, by decide, rfl⟩
  · rw [polyMu_iff _ ![0, 1, 0], not_not]; exact ⟨0, 2, 1, by decide, by decide, by decide, rfl⟩
  · rw [polyMu_iff _ ![0, 0, 1], not_not]; exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  · rw [polyMu_iff _ ![1, 1, 0], not_not]; exact ⟨0, 2, 1, by decide, by decide, by decide, rfl⟩
  · rw [polyMu_iff _ ![1, 0, 1], not_not]; exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩

end RealPolyQuotient

end Papers.arxiv_2503_06739
