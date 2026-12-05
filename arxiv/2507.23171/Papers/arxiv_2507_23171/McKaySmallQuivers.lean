module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import PaperLib.RepresentationTheory.Quiver.McKayQuiver
public import PaperLib.RepresentationTheory.SU2.McKayCorrespondence
public import Papers.arxiv_2507_23171.DihedralCharacters
public import Papers.arxiv_2507_23171.McKayProduct
public import Papers.arxiv_2507_23171.TetrahedralCharacters

/-!
# Explicit McKay Quivers of Cyclic, Dihedral, and Tetrahedral Families

Formalizes Sections 6.1–6.3 (`ssec:MQ.Cnq`, `sssec:MQ.Dnq`, `sssec:MQ.P`, Figures 1–4) of
José Luis Cisneros-Molina and Meral Tosun, *"McKay quivers of small finite subgroups of
$GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms:

* **Section 6.1**: McKay multiplicities and explicit `Quiver.Equiv` for
  $\mathbb{C}_{n,q}$ (`cyclicNatRep n q`), including multiplicity-2 edges at $q = 1$, extended
  Dynkin type $\widetilde{A}_{n-1}$ at $q = n - 1$, and Figure 1 ($\mathbb{C}_{8,q}$,
  $q \in \{1, 3, 5, 7\}$).
* **Section 6.2**: Tensor decompositions `(1354)`, Case A `(1388)`,
  Case B `(1393)`, Case C `(1398)` for $D_{2^k(2r+1)}$, uniform index normalization at wrap-around
  and 5-piece splitting for $\alpha_i$, exact McKay multiplicities, explicit `Quiver.Equiv`, and
  Figures 2–3 ($D_{2^4(3)}$, $D_{2^4(5)}$).
* **Section 6.3**: Tensor decompositions `(1654)`, `(1677)`, `(1710)` for
  $P'_{8\cdot 3^k}$, exact McKay multiplicities, explicit `Quiver.Equiv`, and Figure 4
  ($P'_{8\cdot 3^2}$).

## Formalization notes
* In `ssec:MQ.Cnq` (`MQ-QuotSing.tex` lines 1299–1304), the displayed piecewise formula for
  $a_{ij}$ omits the fourth case $a_{ij} = 2$ when $q = 1$ (commented out on line 1303, though
  described in text on line 1317); formalized with the exact sum
  $([j = i + 1] + [j = i + q])$.
-/

public section

namespace Papers.arxiv_2507_23171

open Multiplicative (ofAdd toAdd)
open TauCeti (AffineDynkinType DoubledQuiver irreducibleCharacters)

/-! ### Shared Character-Inner-Product Multiplicity Helpers -/

private def qEquivTrans {A B C : Type*} [Quiver A] [Quiver B] [Quiver C]
    (e₁ : Quiver.Equiv A B) (e₂ : Quiver.Equiv B C) : Quiver.Equiv A C where
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  homEquiv {a b} := e₁.homEquiv.trans (e₂.homEquiv (a := e₁.objEquiv a) (b := e₁.objEquiv b))

private lemma charInner_add {G : Type*} [Fintype G] (f₁ f₂ h : G → ℂ) :
    charInner G (fun g ↦ f₁ g + f₂ g) h = charInner G f₁ h + charInner G f₂ h := by
  simp only [charInner_def, add_mul, Finset.sum_add_distrib, mul_add]

private lemma mckayMult_of_char_eq_one {G V : Type*} [Group G] [Finite G]
    [DecidableEq (irreducibleCharacters ℂ G)] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (χ χ₁ ψ : irreducibleCharacters ℂ G)
    (h : ∀ g : G, ρ.character g * χ.1 g = χ₁.1 g) :
    ρ.mckayMultiplicity χ ψ = if ψ = χ₁ then 1 else 0 := by
  let _ := Fintype.ofFinite G
  refine Nat.cast_injective (R := ℂ) ?_
  rw [mckayMultiplicity_eq_charInner, show (fun g ↦ ρ.character g * χ.1 g) = χ₁.1 from funext h,
    charInner_irreducible_eq_ite]
  by_cases h1 : χ₁ = ψ
  · rw [ite_eq_left h1, ite_eq_left h1.symm]; norm_num
  · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]; norm_num

private lemma mckayMult_of_char_eq_add {G V : Type*} [Group G] [Finite G]
    [DecidableEq (irreducibleCharacters ℂ G)] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (χ χ₁ χ₂ ψ : irreducibleCharacters ℂ G)
    (h : ∀ g : G, ρ.character g * χ.1 g = χ₁.1 g + χ₂.1 g) :
    ρ.mckayMultiplicity χ ψ = (if ψ = χ₁ then 1 else 0) + (if ψ = χ₂ then 1 else 0) := by
  let _ := Fintype.ofFinite G
  refine Nat.cast_injective (R := ℂ) ?_
  rw [mckayMultiplicity_eq_charInner,
    show (fun g ↦ ρ.character g * χ.1 g) = fun g ↦ χ₁.1 g + χ₂.1 g from funext h,
    charInner_add, charInner_irreducible_eq_ite, charInner_irreducible_eq_ite]
  by_cases h1 : χ₁ = ψ <;> by_cases h2 : χ₂ = ψ
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1.symm, ite_eq_left h2.symm]; norm_num
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1.symm, ite_eq_right (Ne.symm h2)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (Ne.symm h1), ite_eq_left h2.symm]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
    norm_num

private lemma mckayMult_of_char_eq_add3 {G V : Type*} [Group G] [Finite G]
    [DecidableEq (irreducibleCharacters ℂ G)] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (χ χ₁ χ₂ χ₃ ψ : irreducibleCharacters ℂ G)
    (h : ∀ g : G, ρ.character g * χ.1 g = χ₁.1 g + χ₂.1 g + χ₃.1 g) :
    ρ.mckayMultiplicity χ ψ =
      (if ψ = χ₁ then 1 else 0) + (if ψ = χ₂ then 1 else 0) + (if ψ = χ₃ then 1 else 0) := by
  let _ := Fintype.ofFinite G
  refine Nat.cast_injective (R := ℂ) ?_
  rw [mckayMultiplicity_eq_charInner,
    show (fun g ↦ ρ.character g * χ.1 g) = fun g ↦ (χ₁.1 g + χ₂.1 g) + χ₃.1 g from funext h,
    charInner_add, charInner_add, charInner_irreducible_eq_ite, charInner_irreducible_eq_ite,
    charInner_irreducible_eq_ite]
  by_cases h1 : χ₁ = ψ <;> by_cases h2 : χ₂ = ψ <;> by_cases h3 : χ₃ = ψ <;>
    simp only [h1, h2, h3, eq_comm (a := ψ), ↓reduceIte] <;> norm_num

private lemma zeta_pow_mul_add_val (n : ℕ) [NeZero n] (l a b : ZMod n) :
    zeta n ^ (l.val * (a + b).val) = zeta n ^ (l.val * a.val) * zeta n ^ (l.val * b.val) := by
  have hmod (m : ℕ) : zeta n ^ (m % n) = zeta n ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, zeta_pow_self, one_pow, mul_one]
  symm
  rw [← pow_add, ← mul_add, ← hmod (l.val * (a.val + b.val)), ← Nat.mul_mod_mod, ← ZMod.val_add,
    hmod]

private lemma two_pow_succ_sub {k : ℕ} (hk : 1 ≤ k) : 2 * 2 ^ (k - 1) = 2 ^ k := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']

private lemma div_mod_of_eq {n q a b : ℕ} (hb : b < q) (hn : n = a * q + b) :
    n / q = a ∧ n % q = b := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le b) hb
  refine ⟨?_, ?_⟩
  · rw [hn, mul_comm a q, Nat.mul_add_div hq a b, Nat.div_eq_of_lt hb, add_zero]
  · rw [hn, mul_comm a q, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-! ### Section 6.1: McKay Quiver of `C_{n,q}` (`ssec:MQ.Cnq`) -/

section CyclicQuiver

/-- Vertex type $\beta_i$ ($i \in \mathbb{Z}/n\mathbb{Z}$) of the McKay quiver of
$\mathbb{C}_{n,q}$, reusing `TauCeti.CyclicMcKayQuiver`. -/
abbrev CyclicSmallVertex (n q : ℕ) [NeZero n] : Type :=
  TauCeti.CyclicMcKayQuiver n (fun b : Bool ↦ if b then 1 else (q : ZMod n))

private lemma card_subtype_bool (p : Bool → Prop) [DecidablePred p] :
    Nat.card { b : Bool // p b } = (if p true then 1 else 0) + (if p false then 1 else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (Finset.univ : Finset Bool) = {true, false} from by decide, Finset.filter_insert,
    Finset.filter_singleton]
  by_cases ht : p true <;> by_cases hf : p false <;> simp [ht, hf]

theorem cyclicNatRep_character_mul_cyclicIrrep (n q : ℕ) [NeZero n] (i : ZMod n)
    (g : Multiplicative (ZMod n)) :
    (cyclicNatRep n q).character g * (cyclicIrrep n i).character g =
      (cyclicIrrep n (i + 1)).character g + (cyclicIrrep n (i + (q : ZMod n))).character g := by
  obtain ⟨l, rfl⟩ := Multiplicative.ofAdd.surjective g
  have hchar : (cyclicNatRep n q).character =
      ((cyclicIrrep n 1).prod (cyclicIrrep n (q : ZMod n))).character :=
    Representation.char_iso (cyclicNatRepEquivProd n q)
  rw [hchar, Representation.char_prod]
  simp only [character_cyclicIrrep, add_mul, add_comm i 1, add_comm i (q : ZMod n),
    zeta_pow_mul_add_val]

/-- Exact McKay multiplicity formula $a_{ij} = [j \equiv i + 1] + [j \equiv i + q] \pmod{n}$ for
$\mathbb{C}_{n,q}$, including $a_{i,i+1} = 2$ when $q \equiv 1 \pmod{n}$. -/
theorem mckayMultiplicity_cyclicNatRep (n q : ℕ) [NeZero n] (i j : ZMod n) :
    (cyclicNatRep n q).mckayMultiplicity
        (cyclicIrreducibleCharactersEquiv n i) (cyclicIrreducibleCharactersEquiv n j) =
      (if j = i + 1 then 1 else 0) + (if j = i + (q : ZMod n) then 1 else 0) := by
  classical
  rw [mckayMult_of_char_eq_add (cyclicNatRep n q)
    (cyclicIrreducibleCharactersEquiv n i)
    (cyclicIrreducibleCharactersEquiv n (i + 1))
    (cyclicIrreducibleCharactersEquiv n (i + (q : ZMod n)))
    (cyclicIrreducibleCharactersEquiv n j)
    fun g ↦ by simpa using cyclicNatRep_character_mul_cyclicIrrep n q i g]
  simp only [(cyclicIrreducibleCharactersEquiv n).injective.eq_iff]

/-- Complete four-case piecewise form of `a_{ij}` for $\mathbb{C}_{n,q}$ (including the $q \equiv
1$ multiplicity-$2$ case). -/
theorem mckayMultiplicity_cyclicNatRep_cases (n q : ℕ) [NeZero n] (i j : ZMod n) :
    (j ≠ i + 1 ∧ j ≠ i + (q : ZMod n) →
      (cyclicNatRep n q).mckayMultiplicity
        (cyclicIrreducibleCharactersEquiv n i) (cyclicIrreducibleCharactersEquiv n j) = 0) ∧
    (j = i + 1 ∧ j ≠ i + (q : ZMod n) →
      (cyclicNatRep n q).mckayMultiplicity
        (cyclicIrreducibleCharactersEquiv n i) (cyclicIrreducibleCharactersEquiv n j) = 1) ∧
    (j ≠ i + 1 ∧ j = i + (q : ZMod n) →
      (cyclicNatRep n q).mckayMultiplicity
        (cyclicIrreducibleCharactersEquiv n i) (cyclicIrreducibleCharactersEquiv n j) = 1) ∧
    ((q : ZMod n) = 1 ∧ j = i + 1 →
      (cyclicNatRep n q).mckayMultiplicity
        (cyclicIrreducibleCharactersEquiv n i) (cyclicIrreducibleCharactersEquiv n j) = 2) := by
  rw [mckayMultiplicity_cyclicNatRep]
  refine ⟨fun ⟨h1, h2⟩ ↦ by simp [h1, h2], fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_,
    fun ⟨hq1, h1⟩ ↦ by simp [hq1, h1]⟩
  · subst h1
    have hq : i + 1 ≠ i + (q : ZMod n) := h2
    simp [hq]
  · subst h2
    have hq : i + (q : ZMod n) ≠ i + 1 := h1
    simp [hq]

/-- Special case $q = 1$: multiplicity $2$ along the cycle $\beta_i \to \beta_{i+1}$. -/
theorem mckayMultiplicity_cyclicNatRep_one (n : ℕ) [NeZero n] (i : ZMod n) :
    (cyclicNatRep n 1).mckayMultiplicity
      (cyclicIrreducibleCharactersEquiv n i) (cyclicIrreducibleCharactersEquiv n (i + 1)) = 2 := by
  simp [mckayMultiplicity_cyclicNatRep]

/-- Explicit `Quiver.Equiv` between `McKayQuiver (cyclicNatRep n q)` and `CyclicSmallVertex n q`. -/
noncomputable def cyclicNatRepMcKayQuiverEquiv (n q : ℕ) [NeZero n] :
    Quiver.Equiv (Representation.McKayQuiver (cyclicNatRep n q)) (CyclicSmallVertex n q) :=
  Representation.McKayQuiver.quiverEquivOfEquiv (cyclicNatRep n q)
    ((TauCeti.CyclicMcKayQuiver.equivZMod n _).trans (cyclicIrreducibleCharactersEquiv n))
    fun u v ↦ by
      let _ : Fintype (u ⟶ v) := by dsimp [Quiver.Hom]; exact Subtype.fintype _
      have hcard : Fintype.card (u ⟶ v) =
          (cyclicNatRep n q).mckayMultiplicity
            (cyclicIrreducibleCharactersEquiv n u.val)
            (cyclicIrreducibleCharactersEquiv n v.val) := by
        rw [← Nat.card_eq_fintype_card, mckayMultiplicity_cyclicNatRep]
        change Nat.card { b : Bool // u.val + (if b then 1 else (q : ZMod n)) = v.val } = _
        rw [card_subtype_bool]
        simp [eq_comm (a := v.val)]
      exact Fintype.equivFinOfCardEq hcard

/-- Special case $q = n - 1$ ($3 \le n$): `McKayQuiver (cyclicNatRep n (n - 1))` is isomorphic to
the extended Dynkin diagram $\widetilde{A}_{n-1}$. -/
noncomputable def cyclicNatRepPredQuiverEquiv (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Quiver.Equiv (Representation.McKayQuiver (cyclicNatRep n (n - 1)))
      (DoubledQuiver (AffineDynkinType.A (n - 1)).graph) := by
  have h1 : Nonempty ((cyclicNatRep n (n - 1)).Equiv
      ((cyclicIrrep n 1).prod (cyclicIrrep n ((n - 1 : ℕ) : ZMod n)))) := by
    simpa using ⟨cyclicNatRepEquivProd n (n - 1)⟩
  have h2 := (su2NatRep_cyclic_equiv_prod n (by omega)).1
  exact qEquivTrans
    (Representation.McKayQuiver.quiverEquivOfRepEquiv h1.some)
    (qEquivTrans
      (Representation.McKayQuiver.quiverEquivOfRepEquiv h2.some).symm
      (qEquivTrans
        (Representation.McKayQuiver.quiverEquivCompMulEquiv
          (su2NatRep (su2CyclicSubgroup n)) (su2CyclicSubgroupEquiv n).symm)
        (su2CyclicMcKayQuiverEquiv n hn)))

/-- Figure 1 (`fig:MQCnq`): McKay quivers of $\mathbb{C}_{8,q}$ for $q = 1, 3, 5, 7$. -/
theorem fig1_cyclic_8_summary :
    (∀ i : ZMod 8, (cyclicNatRep 8 1).mckayMultiplicity
        (cyclicIrreducibleCharactersEquiv 8 i)
        (cyclicIrreducibleCharactersEquiv 8 (i + 1)) = 2) ∧
    (∀ i j : ZMod 8, ∀ q ∈ ({3, 5} : Finset ℕ),
      (cyclicNatRep 8 q).mckayMultiplicity
          (cyclicIrreducibleCharactersEquiv 8 i) (cyclicIrreducibleCharactersEquiv 8 j) =
        (if j = i + 1 then 1 else 0) + (if j = i + (q : ZMod 8) then 1 else 0)) ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (cyclicNatRep 8 7))
      (DoubledQuiver (AffineDynkinType.A 7).graph)) :=
  ⟨mckayMultiplicity_cyclicNatRep_one 8,
   fun i j q _ ↦ mckayMultiplicity_cyclicNatRep 8 q i j,
   ⟨cyclicNatRepPredQuiverEquiv 8 (by decide)⟩⟩

end CyclicQuiver

/-! ### Section 6.2: McKay Quiver of `D_{2^k(2r+1)}` (`sssec:MQ.Dnq`) -/

section DihedralQuiver

private lemma dihedralRho_character_eq_of_normalForm {k r : ℕ} (hk : 2 ≤ k) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : Representation ℂ (DihedralPresented k r) V)
    (ρ₂ : Representation ℂ (DihedralPresented k r) W)
    (heven : ∀ l q : ℕ,
      ρ₁.character (dihedralX k r ^ (2 * l) * dihedralY k r ^ q) =
        ρ₂.character (dihedralX k r ^ (2 * l) * dihedralY k r ^ q))
    (hodd : ∀ l q : ℕ,
      ρ₁.character (dihedralX k r ^ (2 * l + 1) * dihedralY k r ^ q) =
        ρ₂.character (dihedralX k r ^ (2 * l + 1) * dihedralY k r ^ q)) :
    ρ₁.character = ρ₂.character := by
  ext g
  obtain ⟨⟨p, q⟩, rfl⟩ := (dihedralNormalFormEquiv k r (by omega)).surjective g
  rcases Nat.even_or_odd' p.val with ⟨l, hp | hp⟩
  · simpa [dihedralNormalFormEquiv_apply, hp] using heven l q.val
  · simpa [dihedralNormalFormEquiv_apply, hp] using hodd l q.val

/-- `(1354)`: $\varrho_{1,1} \otimes \alpha_i \cong \varrho_{1, i + 1}$ in
$D_{2^k(2r+1)}$. -/
theorem dihedralNat_tprod_alpha_equiv (k r : ℕ) (hk : 2 ≤ k) (i : ℕ) :
    Nonempty (((dihedralRho k r hk 1 1).tprod (dihedralAlpha k r i)).Equiv
      (dihedralRho k r hk 1 (i + 1))) := by
  refine (character_eq_character_iff_equiv _ _).mpr ?_
  refine dihedralRho_character_eq_of_normalForm hk _ _ (fun l q ↦ ?_) (fun l q ↦ ?_)
  · rw [character_tprod_apply, character_dihedralRho_x_even_mul_y,
      character_dihedralAlpha_normalForm, character_dihedralRho_x_even_mul_y]
    rw [show 2 * l * (i + 1) = 2 * l * 1 + 2 * l * i by ring, pow_add]
    ring
  · rw [character_tprod_apply, character_dihedralRho_x_odd_mul_y,
      character_dihedralRho_x_odd_mul_y, zero_mul]

/-- `(1388)` Case A ($t \neq 1, 2r$):
$\varrho_{1,1} \otimes \varrho_{t,s} \cong \varrho_{t-1, s+1} \oplus \varrho_{t+1, s+1}$. -/
theorem dihedralNat_tprod_rho_caseA_equiv (k r : ℕ) (hk : 2 ≤ k) {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    Nonempty (((dihedralRho k r hk 1 1).tprod (dihedralRho k r hk t s)).Equiv
      ((dihedralRho k r hk (t - 1) (s + 1)).prod (dihedralRho k r hk (t + 1) (s + 1)))) := by
  refine (character_eq_character_iff_equiv _ _).mpr ?_
  refine dihedralRho_character_eq_of_normalForm hk _ _ (fun l q ↦ ?_) (fun l q ↦ ?_)
  · rw [character_tprod_apply, character_prod_apply, character_dihedralRho_x_even_mul_y,
      character_dihedralRho_x_even_mul_y, character_dihedralRho_x_even_mul_y,
      character_dihedralRho_x_even_mul_y]
    have hneg : (-1 : ℂ) ^ ((t - 1) * l) = (-1 : ℂ) ^ ((t + 1) * l) := by
      have ht1 : t + 1 = (t - 1) + 2 := by omega
      rw [ht1, add_mul, pow_add, pow_mul (-1 : ℂ) 2 l, show (-1 : ℂ) ^ 2 = 1 by norm_num,
        one_pow, mul_one]
    have hsgn : (-1 : ℂ) ^ (1 * l) * (-1 : ℂ) ^ (t * l) = (-1 : ℂ) ^ ((t + 1) * l) := by
      rw [← pow_add]; congr 1; ring
    have hz : zeta (2 ^ k) ^ (2 * l * 1) * zeta (2 ^ k) ^ (2 * l * s) =
        zeta (2 ^ k) ^ (2 * l * (s + 1)) := by
      rw [← pow_add]; congr 1; ring
    have hy : (zeta (2 * r + 1) ^ (1 * q) + (zeta (2 * r + 1) ^ (1 * q))⁻¹) *
          (zeta (2 * r + 1) ^ (t * q) + (zeta (2 * r + 1) ^ (t * q))⁻¹) =
        (zeta (2 * r + 1) ^ ((t - 1) * q) + (zeta (2 * r + 1) ^ ((t - 1) * q))⁻¹) +
          (zeta (2 * r + 1) ^ ((t + 1) * q) + (zeta (2 * r + 1) ^ ((t + 1) * q))⁻¹) := by
      set u := zeta (2 * r + 1) ^ q
      have hu : u ≠ 0 := pow_ne_zero q (zeta_ne_zero _)
      have htu : zeta (2 * r + 1) ^ (t * q) = u ^ t := by rw [← pow_mul, mul_comm q t]
      have htm : zeta (2 * r + 1) ^ ((t - 1) * q) = u ^ (t - 1) := by
        rw [← pow_mul, mul_comm q (t - 1)]
      have htp : zeta (2 * r + 1) ^ ((t + 1) * q) = u ^ (t + 1) := by
        rw [← pow_mul, mul_comm q (t + 1)]
      have ht_split : u ^ t = u ^ (t - 1) * u := by
        rw [← pow_succ, Nat.sub_add_cancel ht]
      rw [one_mul, htu, htm, htp, ht_split, pow_succ u t, ht_split]
      field_simp [hu]; ring
    calc
      ((-1 : ℂ) ^ (1 * l) * zeta (2 ^ k) ^ (2 * l * 1) *
          (zeta (2 * r + 1) ^ (1 * q) + (zeta (2 * r + 1) ^ (1 * q))⁻¹)) *
          ((-1 : ℂ) ^ (t * l) * zeta (2 ^ k) ^ (2 * l * s) *
            (zeta (2 * r + 1) ^ (t * q) + (zeta (2 * r + 1) ^ (t * q))⁻¹))
        = ((-1 : ℂ) ^ (1 * l) * (-1 : ℂ) ^ (t * l)) *
            (zeta (2 ^ k) ^ (2 * l * 1) * zeta (2 ^ k) ^ (2 * l * s)) *
            ((zeta (2 * r + 1) ^ (1 * q) + (zeta (2 * r + 1) ^ (1 * q))⁻¹) *
              (zeta (2 * r + 1) ^ (t * q) + (zeta (2 * r + 1) ^ (t * q))⁻¹)) := by ring
      _ = (-1 : ℂ) ^ ((t + 1) * l) * zeta (2 ^ k) ^ (2 * l * (s + 1)) *
            ((zeta (2 * r + 1) ^ ((t - 1) * q) + (zeta (2 * r + 1) ^ ((t - 1) * q))⁻¹) +
              (zeta (2 * r + 1) ^ ((t + 1) * q) + (zeta (2 * r + 1) ^ ((t + 1) * q))⁻¹)) := by
            rw [hsgn, hz, hy]
      _ = (-1 : ℂ) ^ ((t - 1) * l) * zeta (2 ^ k) ^ (2 * l * (s + 1)) *
            (zeta (2 * r + 1) ^ ((t - 1) * q) + (zeta (2 * r + 1) ^ ((t - 1) * q))⁻¹) +
          (-1 : ℂ) ^ ((t + 1) * l) * zeta (2 ^ k) ^ (2 * l * (s + 1)) *
            (zeta (2 * r + 1) ^ ((t + 1) * q) + (zeta (2 * r + 1) ^ ((t + 1) * q))⁻¹) := by
            rw [← hneg]; ring
  · simp only [character_tprod_apply, character_prod_apply, character_dihedralRho_x_odd_mul_y,
      zero_mul, zero_add]

/-- `(1393)` Case B ($t = 1$):
$\varrho_{1,1} \otimes \varrho_{1,s} \cong \alpha_{s+1} \oplus \alpha_{2^{k-1}+s+1} \oplus
\varrho_{2,s+1}$. -/
theorem dihedralNat_tprod_rho_caseB_equiv (k r : ℕ) (hk : 2 ≤ k) (s : ℕ) :
    Nonempty (((dihedralRho k r hk 1 1).tprod (dihedralRho k r hk 1 s)).Equiv
      ((dihedralAlpha k r (s + 1)).prod
        ((dihedralAlpha k r (2 ^ (k - 1) + (s + 1))).prod (dihedralRho k r hk 2 (s + 1))))) := by
  have hA := dihedralNat_tprod_rho_caseA_equiv k r hk (t := 1) le_rfl s
  have h0 := dihedralRho_zero_equiv k r hk (s + 1)
  have h0' : Nonempty (((dihedralRho k r hk 0 (s + 1)).prod (dihedralRho k r hk 2 (s + 1))).Equiv
      ((dihedralAlpha k r (s + 1)).prod
        ((dihedralAlpha k r (2 ^ (k - 1) + (s + 1))).prod (dihedralRho k r hk 2 (s + 1))))) := by
    refine (character_eq_character_iff_equiv _ _).mpr ?_
    ext g
    simp [Representation.char_iso h0.some, add_assoc]
  exact ⟨hA.some.trans h0'.some⟩

/-- `(1398)` Case C ($t = 2r$):
$\varrho_{1,1} \otimes \varrho_{2r,s} \cong \alpha_{2^{k-2}+s+1} \oplus
\alpha_{2^{k-1}+2^{k-2}+s+1} \oplus \varrho_{2r-1, s+1}$. -/
theorem dihedralNat_tprod_rho_caseC_equiv (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (s : ℕ) :
    Nonempty (((dihedralRho k r hk 1 1).tprod (dihedralRho k r hk (2 * r) s)).Equiv
      ((dihedralAlpha k r (2 ^ (k - 2) + (s + 1))).prod
        ((dihedralAlpha k r (2 ^ (k - 1) + 2 ^ (k - 2) + (s + 1))).prod
          (dihedralRho k r hk (2 * r - 1) (s + 1))))) := by
  have hA := dihedralNat_tprod_rho_caseA_equiv k r hk (t := 2 * r) (by omega) s
  have hord := dihedralRho_oddOrder_equiv k r hk (s + 1)
  have hord' : Nonempty (((dihedralRho k r hk (2 * r - 1) (s + 1)).prod
        (dihedralRho k r hk (2 * r + 1) (s + 1))).Equiv
      ((dihedralAlpha k r (2 ^ (k - 2) + (s + 1))).prod
        ((dihedralAlpha k r (2 ^ (k - 1) + 2 ^ (k - 2) + (s + 1))).prod
          (dihedralRho k r hk (2 * r - 1) (s + 1))))) := by
    refine (character_eq_character_iff_equiv _ _).mpr ?_
    ext g
    simp only [character_prod_apply, Representation.char_iso hord.some, add_assoc]
    ring
  exact ⟨hA.some.trans hord'.some⟩

/-- Normalized $t$-index for $\varrho_{t,s}$ after reducing $s$ modulo $2^{k-2}$. -/
@[expose] def dihedralNormT (k r t s : ℕ) : ℕ :=
  if (s / 2 ^ (k - 2)) % 2 = 0 then t else 2 * r + 1 - t

/-- Normalized $s$-index for $\varrho_{t,s}$ modulo $2^{k-2}$. -/
@[expose] def dihedralNormS (k s : ℕ) : ℕ := s % 2 ^ (k - 2)

/-- Canonical `Fin (2 * r) × Fin (2 ^ (k - 2))` representative for $\varrho_{t, s}$. -/
@[expose] def dihedralNormIdx (k r : ℕ) (_hk : 2 ≤ k) (_hr : 1 ≤ r) (t s : ℕ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * r) : Fin (2 * r) × Fin (2 ^ (k - 2)) :=
  (⟨dihedralNormT k r t s - 1, by
      dsimp [dihedralNormT]
      split_ifs <;> omega⟩,
   ⟨dihedralNormS k s, Nat.mod_lt s (Nat.two_pow_pos _)⟩)

private lemma character_dihedralRho_add_halfPow_mul (k r : ℕ) (hk : 2 ≤ k) (t a s : ℕ) :
    (dihedralRho k r hk t (2 ^ (k - 1) * a + s)).character =
      (dihedralRho k r hk t s).character := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, add_right_comm, add_comm (2 ^ (k - 1) * a + s)]
    exact (Representation.char_iso (dihedralRho_add_halfPow_equiv k r hk t _).some).symm.trans ih

/-- Equivalence $\varrho_{t, s} \cong \varrho_{\tilde{t}, \tilde{s}}$ reducing $(t, s)$ into the
fundamental domain $\{1, \dots, 2r\} \times \{0, \dots, 2^{k-2} - 1\}$. -/
theorem dihedralRho_norm_equiv (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * r) (s : ℕ) :
    Nonempty ((dihedralRho k r hk t s).Equiv
      (dihedralRho k r hk ((dihedralNormIdx k r hk hr t s ht1 ht2).1.val + 1)
        (dihedralNormIdx k r hk hr t s ht1 ht2).2.val)) := by
  refine (character_eq_character_iff_equiv _ _).mpr ?_
  have h2k2 : 2 ^ (k - 2) * 2 = 2 ^ (k - 1) := by
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  have hs_div : s = 2 ^ (k - 1) * (s / 2 ^ (k - 2) / 2) +
      (2 ^ (k - 2) * ((s / 2 ^ (k - 2)) % 2) + s % 2 ^ (k - 2)) := by
    calc
      s = 2 ^ (k - 2) * (s / 2 ^ (k - 2)) + s % 2 ^ (k - 2) := (Nat.div_add_mod _ _).symm
      _ = 2 ^ (k - 2) * (2 * (s / 2 ^ (k - 2) / 2) + (s / 2 ^ (k - 2)) % 2) +
            s % 2 ^ (k - 2) := by nth_rw 1 [← Nat.div_add_mod (s / 2 ^ (k - 2)) 2]
      _ = (2 ^ (k - 2) * 2) * (s / 2 ^ (k - 2) / 2) +
            (2 ^ (k - 2) * ((s / 2 ^ (k - 2)) % 2) + s % 2 ^ (k - 2)) := by ring
      _ = 2 ^ (k - 1) * (s / 2 ^ (k - 2) / 2) +
            (2 ^ (k - 2) * ((s / 2 ^ (k - 2)) % 2) + s % 2 ^ (k - 2)) := by rw [h2k2]
  conv_lhs => rw [hs_div, character_dihedralRho_add_halfPow_mul]
  rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ (k - 2)) with hpar | hpar <;>
    simp only [dihedralNormIdx, dihedralNormT, dihedralNormS, hpar]
  · simp [Nat.sub_add_cancel ht1]
  · have hsub := Representation.char_iso
      (dihedralRho_sub_equiv k r hk (t := t) (by omega) (s % 2 ^ (k - 2))).some
    simp only [↓reduceIte, one_ne_zero, mul_one,
      Nat.sub_add_cancel (by omega : 1 ≤ 2 * r + 1 - t)]
    exact hsub.symm

/-- Periodicity isomorphism $\alpha_{j + 2^k m} \cong \alpha_j$ for $D_{2^k(2r+1)}$. -/
theorem dihedralAlpha_mod_equiv (k r j : ℕ) :
    Nonempty ((dihedralAlpha k r j).Equiv (dihedralAlpha k r (j % 2 ^ k))) := by
  have heq : dihedralAlpha k r j = dihedralAlpha k r (j % 2 ^ k) := by
    have hu : (dihedralAlpha k r j).toHomUnits = (dihedralAlpha k r (j % 2 ^ k)).toHomUnits := by
      refine dihedralPresented_hom_ext (Units.ext (LinearMap.ext fun z ↦ ?_))
        (Units.ext (LinearMap.ext fun z ↦ ?_))
      · change dihedralAlpha k r j (dihedralX k r) z =
          dihedralAlpha k r (j % 2 ^ k) (dihedralX k r) z
        rw [dihedralAlpha_x, dihedralAlpha_x]
        have hmod : zeta (2 ^ k) ^ (j % 2 ^ k) = zeta (2 ^ k) ^ j := by
          conv_rhs => rw [← Nat.mod_add_div j (2 ^ k), pow_add, pow_mul, zeta_pow_self, one_pow,
            mul_one]
        rw [hmod]
      · change dihedralAlpha k r j (dihedralY k r) z =
          dihedralAlpha k r (j % 2 ^ k) (dihedralY k r) z
        rw [dihedralAlpha_y, dihedralAlpha_y]
    exact MonoidHom.ext fun g ↦ Units.ext_iff.mp (DFunLike.congr_fun hu g)
  exact ⟨heq ▸ Representation.Equiv.refl _⟩

private lemma dihedralAlpha_mod_character (k r j : ℕ) :
    (dihedralAlpha k r j).character = (dihedralAlpha k r (j % 2 ^ k)).character :=
  Representation.char_iso (dihedralAlpha_mod_equiv k r j).some

/-- Vertices of the McKay quiver $Q_{\varrho_{1,1}}(D_{2^k(2r+1)})$: $2^k$ one-dimensional vertices
$\alpha_j$ and $2r \cdot 2^{k-2}$ two-dimensional vertices $\varrho_{t+1, s}$. -/
inductive DihedralSmallVertex (k r : ℕ) : Type
  | oneDim (j : Fin (2 ^ k))
  | twoDim (t : Fin (2 * r)) (s : Fin (2 ^ (k - 2)))
  deriving DecidableEq

/-- Canonical equivalence from `DihedralSmallVertex k r` to
`Fin (2 ^ k) ⊕ (Fin (2 * r) × Fin (2 ^ (k - 2)))`. -/
def dihedralSmallVertexEquivSum (k r : ℕ) :
    DihedralSmallVertex k r ≃ Fin (2 ^ k) ⊕ (Fin (2 * r) × Fin (2 ^ (k - 2))) where
  toFun
    | .oneDim j => .inl j
    | .twoDim t s => .inr (t, s)
  invFun
    | .inl j => .oneDim j
    | .inr (t, s) => .twoDim t s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

@[simp] theorem dihedralSmallVertexEquivSum_oneDim (k r : ℕ) (j : Fin (2 ^ k)) :
    dihedralSmallVertexEquivSum k r (.oneDim j) = .inl j := by rfl

@[simp] theorem dihedralSmallVertexEquivSum_twoDim (k r : ℕ) (t : Fin (2 * r))
    (s : Fin (2 ^ (k - 2))) :
    dihedralSmallVertexEquivSum k r (.twoDim t s) = .inr (t, s) := by rfl

/-- Explicit canonical target vertex `DihedralSmallVertex` for $\varrho_{t,s}$ (`1 ≤ t ≤ 2r`). -/
@[expose] def dihedralNormVertex (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (t s : ℕ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * r) : DihedralSmallVertex k r :=
  let p := dihedralNormIdx k r hk hr t s ht1 ht2
  .twoDim p.1 p.2

/-- Explicit adjacency predicate for $Q_{\varrho_{1,1}}(D_{2^k(2r+1)})$ matching Section 6.2
`(1408)–(1439)`. -/
@[expose] def dihedralSmallAdj (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (u v : DihedralSmallVertex k r) : Prop :=
  match u with
  | .oneDim i =>
    v = dihedralNormVertex k r hk hr 1 (i.val + 1) le_rfl (by omega)
  | .twoDim t s =>
    if ht0 : t.val = 0 then
      v = .oneDim ⟨(s.val + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∨
      v = .oneDim ⟨(2 ^ (k - 1) + (s.val + 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∨
      v = dihedralNormVertex k r hk hr 2 (s.val + 1) (by omega) (by omega)
    else if htr : t.val + 1 = 2 * r then
      v = .oneDim ⟨(2 ^ (k - 2) + (s.val + 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∨
      v = .oneDim ⟨(2 ^ (k - 1) + 2 ^ (k - 2) + (s.val + 1)) % 2 ^ k,
            Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∨
      v = dihedralNormVertex k r hk hr (2 * r - 1) (s.val + 1) (by omega) (by omega)
    else
      v = dihedralNormVertex k r hk hr t.val (s.val + 1) (by omega) (by omega) ∨
      v = dihedralNormVertex k r hk hr (t.val + 2) (s.val + 1) (by omega) (by omega)

theorem dihedralNormVertex_def (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (t s : ℕ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * r) :
    dihedralNormVertex k r hk hr t s ht1 ht2 =
      .twoDim ⟨(if (s / 2 ^ (k - 2)) % 2 = 0 then t else 2 * r + 1 - t) - 1,
        by split_ifs <;> omega⟩ ⟨s % 2 ^ (k - 2), Nat.mod_lt s (Nat.two_pow_pos _)⟩ := rfl

theorem dihedralSmallAdj_oneDim (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (i : Fin (2 ^ k)) (v : DihedralSmallVertex k r) :
    dihedralSmallAdj k r hk hr (.oneDim i) v ↔
      v = dihedralNormVertex k r hk hr 1 (i.val + 1) le_rfl (by omega) := Iff.rfl

theorem dihedralSmallAdj_twoDim (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (t : Fin (2 * r)) (s : Fin (2 ^ (k - 2))) (v : DihedralSmallVertex k r) :
    dihedralSmallAdj k r hk hr (.twoDim t s) v ↔
      if ht0 : t.val = 0 then
        v = .oneDim ⟨(s.val + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∨
        v = .oneDim ⟨(2 ^ (k - 1) + (s.val + 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∨
        v = dihedralNormVertex k r hk hr 2 (s.val + 1) (by omega) (by omega)
      else if htr : t.val + 1 = 2 * r then
        v = .oneDim ⟨(2 ^ (k - 2) + (s.val + 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∨
        v = .oneDim ⟨(2 ^ (k - 1) + 2 ^ (k - 2) + (s.val + 1)) % 2 ^ k,
              Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∨
        v = dihedralNormVertex k r hk hr (2 * r - 1) (s.val + 1) (by omega) (by omega)
      else
        v = dihedralNormVertex k r hk hr t.val (s.val + 1) (by omega) (by omega) ∨
        v = dihedralNormVertex k r hk hr (t.val + 2) (s.val + 1) (by omega) (by omega) :=
  Iff.rfl

/-- Scoped computable `Decidable` instance for `dihedralSmallAdj`. -/
scoped instance instDecidableDihedralSmallAdj (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (u v : DihedralSmallVertex k r) : Decidable (dihedralSmallAdj k r hk hr u v) := by
  cases u <;> simp only [dihedralSmallAdj] <;> infer_instance

/-- Directed quiver structure on `DihedralSmallVertex k r` with simple edges given by
`dihedralSmallAdj`. -/
instance instQuiverDihedralSmallVertex (k r : ℕ) :
    Quiver.{0} (DihedralSmallVertex k r) where
  Hom u v :=
    if h : 2 ≤ k ∧ 1 ≤ r then
      let _ := instDecidableDihedralSmallAdj k r h.1 h.2 u v
      Fin (if dihedralSmallAdj k r h.1 h.2 u v then 1 else 0)
    else Fin 0

/-- Exact 5-case characterization of the unique out-arrow $\alpha_i \to \varrho_{1, i+1}$ in
`sssec:MQ.Dnq` (`MQ-QuotSing.tex` lines 1408–1412). -/
theorem dihedralSmall_oneDim_target_cases (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (i : Fin (2 ^ k)) :
    let v := dihedralNormVertex k r hk hr 1 (i.val + 1) le_rfl (by omega)
    (∀ h : i.val + 1 < 2 ^ (k - 2),
      v = .twoDim ⟨0, by omega⟩ ⟨i.val + 1, h⟩) ∧
    (∀ j : Fin (2 ^ (k - 2)), i.val + 1 = 2 ^ (k - 2) + j.val →
      v = .twoDim ⟨2 * r - 1, by omega⟩ j) ∧
    (∀ j : Fin (2 ^ (k - 2)), i.val + 1 = 2 ^ (k - 1) + j.val →
      v = .twoDim ⟨0, by omega⟩ j) ∧
    (∀ j : Fin (2 ^ (k - 2)), i.val + 1 = 3 * 2 ^ (k - 2) + j.val →
      v = .twoDim ⟨2 * r - 1, by omega⟩ j) ∧
    (i.val + 1 = 2 ^ k →
      v = .twoDim ⟨0, by omega⟩ ⟨0, Nat.two_pow_pos _⟩) := by
  have h2k2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
    simpa [Nat.sub_sub] using two_pow_succ_sub (k := k - 1) (by omega)
  have h2k : 4 * 2 ^ (k - 2) = 2 ^ k := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_assoc, h2k2, two_pow_succ_sub (by omega)]
  have hq0 : 0 < 2 ^ (k - 2) := Nat.two_pow_pos _
  refine ⟨fun h1 ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun h1 ↦ ?_⟩ <;>
    simp only [dihedralNormVertex, dihedralNormIdx, dihedralNormT, dihedralNormS]
  · obtain ⟨hd, hm⟩ := div_mod_of_eq (n := i.val + 1) (q := 2 ^ (k - 2)) (a := 0) h1 (by ring)
    simp only [hd, hm, Nat.zero_mod, ↓reduceIte, Nat.sub_self]
  · obtain ⟨hd, hm⟩ :=
      div_mod_of_eq (n := i.val + 1) (q := 2 ^ (k - 2)) (a := 1) j.isLt (by rw [hj]; ring)
    simp only [hd, hm, show (1 : ℕ) % 2 = 1 by decide, one_ne_zero, ↓reduceIte]
    exact congrArg₂ DihedralSmallVertex.twoDim (Fin.ext (by simp)) rfl
  · obtain ⟨hd, hm⟩ :=
      div_mod_of_eq (n := i.val + 1) (q := 2 ^ (k - 2)) (a := 2) j.isLt
        (by rw [hj, ← h2k2])
    simp only [hd, hm, Nat.mod_self, ↓reduceIte, Nat.sub_self]
  · obtain ⟨hd, hm⟩ :=
      div_mod_of_eq (n := i.val + 1) (q := 2 ^ (k - 2)) (a := 3) j.isLt (by rw [hj])
    simp only [hd, hm, show (3 : ℕ) % 2 = 1 by decide, one_ne_zero, ↓reduceIte]
    exact congrArg₂ DihedralSmallVertex.twoDim (Fin.ext (by simp)) rfl
  · obtain ⟨hd, hm⟩ :=
      div_mod_of_eq (n := i.val + 1) (q := 2 ^ (k - 2)) (a := 4) hq0
        (by rw [h1, ← h2k]; ring)
    simp only [hd, hm, show (4 : ℕ) % 2 = 0 by decide, ↓reduceIte, Nat.sub_self]

/-- Exact McKay multiplicities of $D_{2^k(2r+1)}$ relative to $\varrho_{1,1}$ match
`dihedralSmallAdj`. -/
theorem mckayMultiplicity_dihedralRho_eq_ite (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (u v : DihedralSmallVertex k r) :
    (dihedralRho k r hk 1 1).mckayMultiplicity
        (dihedralIrreducibleCharactersEquiv k r hk (dihedralSmallVertexEquivSum k r u))
        (dihedralIrreducibleCharactersEquiv k r hk (dihedralSmallVertexEquivSum k r v)) =
      let _ := instDecidableDihedralSmallAdj k r hk hr u v
      if dihedralSmallAdj k r hk hr u v then 1 else 0 := by
  classical
  have hv_norm {t s : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * r) :
      (dihedralRho k r hk t s).character =
        (dihedralIrreducibleCharactersEquiv k r hk
          (dihedralSmallVertexEquivSum k r (dihedralNormVertex k r hk hr t s ht1 ht2))).1 := by
    have hnorm := Representation.char_iso (dihedralRho_norm_equiv k r hk hr ht1 ht2 s).some
    simpa [dihedralNormVertex, dihedralNormIdx] using hnorm
  have ha_mod (j : ℕ) : (dihedralAlpha k r j).character =
      (dihedralIrreducibleCharactersEquiv k r hk
        (dihedralSmallVertexEquivSum k r
          (.oneDim ⟨j % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩))).1 := by
    simpa using dihedralAlpha_mod_character k r j
  rcases u with i | ⟨t, s⟩
  · have hmul : ∀ g : DihedralPresented k r,
        (dihedralRho k r hk 1 1).character g *
          (dihedralIrreducibleCharactersEquiv k r hk
            (dihedralSmallVertexEquivSum k r (.oneDim i))).1 g =
          (dihedralIrreducibleCharactersEquiv k r hk
            (dihedralSmallVertexEquivSum k r
              (dihedralNormVertex k r hk hr 1 (i.val + 1) le_rfl (by omega)))).1 g := by
      intro g
      have h1 := congrFun
        (Representation.char_iso (dihedralNat_tprod_alpha_equiv k r hk i.val).some) g
      have h2 := congrFun (hv_norm (t := 1) (s := i.val + 1) le_rfl (by omega)) g
      rw [dihedralSmallVertexEquivSum_oneDim, dihedralIrreducibleCharactersEquiv_inl]
      rw [Representation.char_tensor] at h1
      exact h1.trans h2
    rw [mckayMult_of_char_eq_one _ _ _ _ hmul]
    simp only [dihedralSmallAdj, (dihedralIrreducibleCharactersEquiv k r hk).injective.eq_iff,
      (dihedralSmallVertexEquivSum k r).injective.eq_iff]
  · by_cases ht0 : t.val = 0
    · let a1 : DihedralSmallVertex k r :=
        .oneDim ⟨(s.val + 1) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let a2 : DihedralSmallVertex k r :=
        .oneDim ⟨(2 ^ (k - 1) + (s.val + 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let b3 : DihedralSmallVertex k r :=
        dihedralNormVertex k r hk hr 2 (s.val + 1) (by omega) (by omega)
      have hne12 : a1 ≠ a2 := fun h ↦ by
        have hv1 := congrArg (fun x ↦ match x with | .oneDim j => j.val | .twoDim _ _ => 0) h
        dsimp [a1, a2] at hv1
        have hs1 : s.val + 1 ≤ 2 ^ (k - 2) := s.isLt
        have h2k2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
          simpa [Nat.sub_sub] using two_pow_succ_sub (k := k - 1) (by omega)
        have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := two_pow_succ_sub (by omega)
        have hlt1 : s.val + 1 < 2 ^ k := by omega
        have hlt2 : 2 ^ (k - 1) + (s.val + 1) < 2 ^ k := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv1
        have : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
        omega
      have hne13 : a1 ≠ b3 := fun h ↦ by dsimp [a1, b3, dihedralNormVertex] at h; cases h
      have hne23 : a2 ≠ b3 := fun h ↦ by dsimp [a2, b3, dihedralNormVertex] at h; cases h
      have hmul : ∀ g : DihedralPresented k r,
          (dihedralRho k r hk 1 1).character g *
            (dihedralIrreducibleCharactersEquiv k r hk
              (dihedralSmallVertexEquivSum k r (.twoDim t s))).1 g =
            (dihedralIrreducibleCharactersEquiv k r hk
              (dihedralSmallVertexEquivSum k r a1)).1 g +
            (dihedralIrreducibleCharactersEquiv k r hk
              (dihedralSmallVertexEquivSum k r a2)).1 g +
            (dihedralIrreducibleCharactersEquiv k r hk
              (dihedralSmallVertexEquivSum k r b3)).1 g := by
        intro g
        have hB := congrFun
          (Representation.char_iso (dihedralNat_tprod_rho_caseB_equiv k r hk s.val).some) g
        simp only [Representation.char_tensor, Representation.char_prod, Pi.mul_apply] at hB
        have h1 := congrFun (ha_mod (s.val + 1)) g
        have h2 := congrFun (ha_mod (2 ^ (k - 1) + (s.val + 1))) g
        have h3 := congrFun (hv_norm (t := 2) (s := s.val + 1) (by omega) (by omega)) g
        rw [dihedralSmallVertexEquivSum_twoDim, dihedralIrreducibleCharactersEquiv_inr, ht0,
          zero_add]
        dsimp only [a1, a2, b3]
        rw [hB, h1, h2, h3, add_assoc]
      rw [mckayMult_of_char_eq_add3 _ _ _ _ _ _ hmul]
      simp only [dihedralSmallAdj, ht0, ↓reduceDIte,
        (dihedralIrreducibleCharactersEquiv k r hk).injective.eq_iff,
        (dihedralSmallVertexEquivSum k r).injective.eq_iff]
      change (if v = a1 then 1 else 0) + (if v = a2 then 1 else 0) +
          (if v = b3 then 1 else 0) =
        if v = a1 ∨ v = a2 ∨ v = b3 then 1 else 0
      by_cases h1 : v = a1 <;> by_cases h2 : v = a2 <;> by_cases h3 : v = b3 <;>
        simp_all
    · by_cases htr : t.val + 1 = 2 * r
      · let a1 : DihedralSmallVertex k r :=
          .oneDim ⟨(2 ^ (k - 2) + (s.val + 1)) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
        let a2 : DihedralSmallVertex k r :=
          .oneDim ⟨(2 ^ (k - 1) + 2 ^ (k - 2) + (s.val + 1)) % 2 ^ k,
            Nat.mod_lt _ (Nat.two_pow_pos k)⟩
        let b3 : DihedralSmallVertex k r :=
          dihedralNormVertex k r hk hr (2 * r - 1) (s.val + 1) (by omega) (by omega)
        have hne12 : a1 ≠ a2 := fun h ↦ by
          have hv1 := congrArg (fun x ↦ match x with | .oneDim j => j.val | .twoDim _ _ => 0) h
          dsimp [a1, a2] at hv1
          have hs1 : s.val + 1 ≤ 2 ^ (k - 2) := s.isLt
          have h2k2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
            simpa [Nat.sub_sub] using two_pow_succ_sub (k := k - 1) (by omega)
          have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := two_pow_succ_sub (by omega)
          have hlt1 : 2 ^ (k - 2) + (s.val + 1) < 2 ^ k := by omega
          have hle2 : 2 ^ (k - 1) + 2 ^ (k - 2) + (s.val + 1) ≤ 2 ^ k := by omega
          rcases lt_or_eq_of_le hle2 with hlt2 | heq2
          · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv1
            have : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
            omega
          · rw [heq2, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hv1
            have : 0 < 2 ^ (k - 2) := Nat.two_pow_pos _
            omega
        have hne13 : a1 ≠ b3 := fun h ↦ by dsimp [a1, b3, dihedralNormVertex] at h; cases h
        have hne23 : a2 ≠ b3 := fun h ↦ by dsimp [a2, b3, dihedralNormVertex] at h; cases h
        have hmul : ∀ g : DihedralPresented k r,
            (dihedralRho k r hk 1 1).character g *
              (dihedralIrreducibleCharactersEquiv k r hk
                (dihedralSmallVertexEquivSum k r (.twoDim t s))).1 g =
              (dihedralIrreducibleCharactersEquiv k r hk
                (dihedralSmallVertexEquivSum k r a1)).1 g +
              (dihedralIrreducibleCharactersEquiv k r hk
                (dihedralSmallVertexEquivSum k r a2)).1 g +
              (dihedralIrreducibleCharactersEquiv k r hk
                (dihedralSmallVertexEquivSum k r b3)).1 g := by
          intro g
          have hC := congrFun
            (Representation.char_iso (dihedralNat_tprod_rho_caseC_equiv k r hk hr s.val).some) g
          simp only [Representation.char_tensor, Representation.char_prod, Pi.mul_apply] at hC
          have h1 := congrFun (ha_mod (2 ^ (k - 2) + (s.val + 1))) g
          have h2 := congrFun (ha_mod (2 ^ (k - 1) + 2 ^ (k - 2) + (s.val + 1))) g
          have h3 := congrFun (hv_norm (t := 2 * r - 1) (s := s.val + 1) (by omega) (by omega)) g
          rw [dihedralSmallVertexEquivSum_twoDim, dihedralIrreducibleCharactersEquiv_inr, htr]
          dsimp only [a1, a2, b3]
          rw [hC, h1, h2, h3]; exact (add_assoc _ _ _).symm
        rw [mckayMult_of_char_eq_add3 _ _ _ _ _ _ hmul]
        simp only [dihedralSmallAdj, ht0, htr, ↓reduceDIte,
          (dihedralIrreducibleCharactersEquiv k r hk).injective.eq_iff,
          (dihedralSmallVertexEquivSum k r).injective.eq_iff]
        change (if v = a1 then 1 else 0) + (if v = a2 then 1 else 0) +
            (if v = b3 then 1 else 0) =
          if v = a1 ∨ v = a2 ∨ v = b3 then 1 else 0
        by_cases h1 : v = a1 <;> by_cases h2 : v = a2 <;> by_cases h3 : v = b3 <;>
          simp_all
      · let b1 : DihedralSmallVertex k r :=
          dihedralNormVertex k r hk hr t.val (s.val + 1) (by omega) (by omega)
        let b2 : DihedralSmallVertex k r :=
          dihedralNormVertex k r hk hr (t.val + 2) (s.val + 1) (by omega) (by omega)
        have hne12 : b1 ≠ b2 := fun h ↦ by
          have ht_eq := congrArg (fun x ↦ match x with | .oneDim _ => 0 | .twoDim a _ => a.val) h
          dsimp [b1, b2, dihedralNormVertex, dihedralNormIdx, dihedralNormT] at ht_eq
          split_ifs at ht_eq <;> omega
        have hmul : ∀ g : DihedralPresented k r,
            (dihedralRho k r hk 1 1).character g *
              (dihedralIrreducibleCharactersEquiv k r hk
                (dihedralSmallVertexEquivSum k r (.twoDim t s))).1 g =
              (dihedralIrreducibleCharactersEquiv k r hk
                (dihedralSmallVertexEquivSum k r b1)).1 g +
              (dihedralIrreducibleCharactersEquiv k r hk
                (dihedralSmallVertexEquivSum k r b2)).1 g := by
          intro g
          have hA := congrFun (Representation.char_iso
            (dihedralNat_tprod_rho_caseA_equiv k r hk (t := t.val + 1) (by omega) s.val).some) g
          simp only [Representation.char_tensor, Representation.char_prod, Pi.mul_apply,
            Nat.add_sub_cancel] at hA
          have h1 := congrFun (hv_norm (t := t.val) (s := s.val + 1) (by omega) (by omega)) g
          have h2 := congrFun (hv_norm (t := t.val + 2) (s := s.val + 1) (by omega) (by omega)) g
          rw [dihedralSmallVertexEquivSum_twoDim, dihedralIrreducibleCharactersEquiv_inr]
          dsimp only [b1, b2]
          rw [hA, h1, h2]
        rw [mckayMult_of_char_eq_add _ _ _ _ _ hmul]
        simp only [dihedralSmallAdj, ht0, htr, ↓reduceDIte,
          (dihedralIrreducibleCharactersEquiv k r hk).injective.eq_iff,
          (dihedralSmallVertexEquivSum k r).injective.eq_iff]
        change (if v = b1 then 1 else 0) + (if v = b2 then 1 else 0) =
          if v = b1 ∨ v = b2 then 1 else 0
        by_cases h1 : v = b1 <;> by_cases h2 : v = b2 <;> simp_all

/-- Explicit `Quiver.Equiv` between `McKayQuiver (dihedralRho k r hk 1 1)` and
`DihedralSmallVertex k r` for `2 ≤ k` and `1 ≤ r`. -/
noncomputable def dihedralNatRepMcKayQuiverEquiv (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    Quiver.Equiv (Representation.McKayQuiver (dihedralRho k r hk 1 1))
      (DihedralSmallVertex k r) :=
  Representation.McKayQuiver.quiverEquivOfEquiv (dihedralRho k r hk 1 1)
    ((dihedralSmallVertexEquivSum k r).trans (dihedralIrreducibleCharactersEquiv k r hk))
    fun u v ↦ by
      have hu : (u ⟶ v) = Fin (if dihedralSmallAdj k r hk hr u v then 1 else 0) := by
        change (if h : 2 ≤ k ∧ 1 ≤ r then
          Fin (if dihedralSmallAdj k r h.1 h.2 u v then 1 else 0) else Fin 0) = _
        rw [dite_eq_left ⟨hk, hr⟩]
      exact (Equiv.cast (by rw [hu])).trans (finCongr <| by
        rw [← mckayMultiplicity_dihedralRho_eq_ite k r hk hr u v]
        rfl)

/-- Figures 2–3 (`fig:MQ:D4.1`, `fig:MQ:D4.2`): $D_{2^4(3)}$ ($24$ vertices: $16 + 8$) and
$D_{2^4(5)}$ ($32$ vertices: $16 + 16$), with explicit quiver equivalence and representative
edges. -/
theorem fig2_fig3_dihedral_summary :
    Nat.card (DihedralSmallVertex 4 1) = 24 ∧
    Nat.card (DihedralSmallVertex 4 2) = 32 ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (dihedralRho 4 1 (by decide) 1 1))
      (DihedralSmallVertex 4 1)) ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (dihedralRho 4 2 (by decide) 1 1))
      (DihedralSmallVertex 4 2)) ∧
    dihedralSmallAdj 4 1 (by decide) (by decide)
      (.oneDim ⟨15, by decide⟩) (.twoDim ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
    dihedralSmallAdj 4 1 (by decide) (by decide)
      (.twoDim ⟨0, by decide⟩ ⟨3, by decide⟩) (.twoDim ⟨0, by decide⟩ ⟨0, by decide⟩) := by
  refine ⟨?_, ?_, ⟨dihedralNatRepMcKayQuiverEquiv 4 1 (by decide) (by decide)⟩,
    ⟨dihedralNatRepMcKayQuiverEquiv 4 2 (by decide) (by decide)⟩, ?_, ?_⟩
  · simp [Nat.card_congr (dihedralSmallVertexEquivSum 4 1)]
  · simp [Nat.card_congr (dihedralSmallVertexEquivSum 4 2)]
  · simp [dihedralSmallAdj, dihedralNormVertex, dihedralNormIdx, dihedralNormT, dihedralNormS]
  · simp [dihedralSmallAdj, dihedralNormVertex, dihedralNormIdx, dihedralNormT, dihedralNormS]

end DihedralQuiver

/-! ### Section 6.3: McKay Quiver of `P'_{8·3^k}` (`sssec:MQ.P`) -/

section TetrahedralQuiver

private lemma tetraZeta_pow_third (k : ℕ) (hk : 1 ≤ k) :
    tetraZeta k ^ (3 ^ (k - 1)) = tetraOmega3 := by
  have h3k : (3 : ℂ) * (3 ^ (k - 1) : ℕ) = (3 ^ k : ℕ) := by
    exact_mod_cast (by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ'] : 3 * 3 ^ (k - 1) =
      3 ^ k)
  rw [tetraZeta_def, tetraOmega3_def, ← Complex.exp_nat_mul]
  congr 1
  have hne : (3 : ℂ) ^ k ≠ 0 := by norm_cast; exact pow_ne_zero k (by decide)
  calc
    ((3 ^ (k - 1) : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / ((3 ^ k : ℕ) : ℂ))
      = (3 * ((3 ^ (k - 1) : ℕ) : ℂ)) * (2 * ↑Real.pi * Complex.I) / (3 * ((3 ^ k : ℕ) : ℂ)) :=
          by ring
    _ = ((3 ^ k : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) / (3 * ((3 ^ k : ℕ) : ℂ)) := by rw [h3k]
    _ = 2 * ↑Real.pi * Complex.I / 3 := by
          push_cast at hne ⊢
          field_simp [hne]

private lemma tetraRho_character_eq_of_conjClasses {k : ℕ} (hk : 1 ≤ k) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ₁ : Representation ℂ (TetraPresented k) V)
    (ρ₂ : Representation ℂ (TetraPresented k) W)
    (hrep : ∀ (t : Fin 7) (l : Fin (3 ^ (k - 1))),
      ρ₁.character (tetraClassRep k t l) = ρ₂.character (tetraClassRep k t l)) :
    ρ₁.character = ρ₂.character := by
  ext g
  obtain ⟨⟨t, l⟩, htl⟩ := (tetraConjClassesEquiv k hk).surjective (ConjClasses.mk g)
  obtain ⟨c, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (tetraConjClassesEquiv_apply k hk (t, l) ▸ htl))
  rw [Representation.char_conj, Representation.char_conj, hrep t l]

/-- `(1654)`: $\varrho_1 \otimes \alpha_i \cong \varrho_{i+1}$ in $P'_{8\cdot 3^k}$. -/
theorem tetraNat_tprod_alpha_equiv (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    Nonempty (((tetraRho k hk 1).tprod (tetraAlpha k i)).Equiv (tetraRho k hk (i + 1))) := by
  refine (character_eq_character_iff_equiv _ _).mpr ?_
  refine tetraRho_character_eq_of_conjClasses hk _ _ fun t l ↦ ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := (tetra_character_table k hk i 0 l).1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := character_tetraRho_reps k hk 1 l
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := character_tetraRho_reps k hk (i + 1) l
  rw [character_tprod_apply, ← tetraChi_def k i]
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by fin_cases t <;> simp
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [a0, b0, c0, mul_add, pow_add]; ring
  · simp [a1, b1, c1, mul_add, pow_add]; ring
  · simp [a2, b2, c2, mul_add, pow_add]; ring
  · simp [a3, b3, c3, mul_add, pow_add]; ring
  · simp [a4, b4, c4, mul_add, pow_add]; ring
  · simp [a5, b5, c5, mul_add, pow_add]; ring
  · simp [a6, b6, c6]

/-- `(1677)`: $\varrho_1 \otimes \varrho_i \cong \alpha_{i+1} \oplus \varsigma_{i+1}$ in
$P'_{8\cdot 3^k}$. -/
theorem tetraNat_tprod_rho_equiv (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    Nonempty (((tetraRho k hk 1).tprod (tetraRho k hk i)).Equiv
      ((tetraAlpha k (i + 1)).prod (tetraVarsigma k hk (i + 1)))) := by
  refine (character_eq_character_iff_equiv _ _).mpr ?_
  refine tetraRho_character_eq_of_conjClasses hk _ _ fun t l ↦ ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := (tetra_character_table k hk (i + 1) 0 l).1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := character_tetraRho_reps k hk 1 l
  obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := character_tetraRho_reps k hk i l
  obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := character_tetraVarsigma_reps k hk (i + 1) l
  rw [character_tprod_apply, character_prod_apply, ← tetraChi_def k (i + 1)]
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by fin_cases t <;> simp
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [a0, b0, d0, v0, mul_add, pow_add]; ring
  · simp [a1, b1, d1, v1, mul_add, pow_add]; ring
  · simp [a2, b2, d2, v2, mul_add, pow_add]; ring
  · simp [a3, b3, d3, v3, mul_add, pow_add]; ring
  · simp [a4, b4, d4, v4, mul_add, pow_add]; ring
  · simp [a5, b5, d5, v5, mul_add, pow_add]; ring
  · simp [a6, b6, d6, v6]

/-- `(1710)`: $\varrho_1 \otimes \varsigma_s \cong \varrho_{s+1} \oplus
\varrho_{3^{k-1}+s+1} \oplus \varrho_{2\cdot 3^{k-1}+s+1}$ in $P'_{8\cdot 3^k}$. -/
theorem tetraNat_tprod_varsigma_equiv (k : ℕ) (hk : 1 ≤ k) (s : ℕ) :
    Nonempty (((tetraRho k hk 1).tprod (tetraVarsigma k hk s)).Equiv
      ((tetraRho k hk (s + 1)).prod
        ((tetraRho k hk (3 ^ (k - 1) + (s + 1))).prod
          (tetraRho k hk (2 * 3 ^ (k - 1) + (s + 1)))))) := by
  refine (character_eq_character_iff_equiv _ _).mpr ?_
  have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hzeta_shift (l a : ℕ) :
      tetraZeta k ^ (3 * l * (a * 3 ^ (k - 1))) = 1 := by
    rw [show 3 * l * (a * 3 ^ (k - 1)) = 3 ^ k * (l * a) by rw [← h3k]; ring,
      pow_mul, tetraZeta_pow_self, one_pow]
  have hsum_m1 (l : ℕ) :
      tetraZeta k ^ ((3 * l + 1) * (s + 1)) +
        tetraZeta k ^ ((3 * l + 1) * (3 ^ (k - 1) + (s + 1))) +
        tetraZeta k ^ ((3 * l + 1) * (2 * 3 ^ (k - 1) + (s + 1))) = 0 := by
    have h1 : tetraZeta k ^ ((3 * l + 1) * (3 ^ (k - 1) + (s + 1))) =
        tetraOmega3 * tetraZeta k ^ ((3 * l + 1) * (s + 1)) := by
      rw [mul_add, pow_add, show (3 * l + 1) * 3 ^ (k - 1) = 3 ^ k * l + 3 ^ (k - 1) by
        rw [← h3k]; ring, pow_add, pow_mul, tetraZeta_pow_self, one_pow, one_mul,
        tetraZeta_pow_third k hk]
    have h2 : tetraZeta k ^ ((3 * l + 1) * (2 * 3 ^ (k - 1) + (s + 1))) =
        tetraOmega3 ^ 2 * tetraZeta k ^ ((3 * l + 1) * (s + 1)) := by
      rw [mul_add, pow_add, show (3 * l + 1) * (2 * 3 ^ (k - 1)) =
        3 ^ k * (2 * l) + 3 ^ (k - 1) * 2 by rw [← h3k]; ring,
        pow_add, pow_mul, tetraZeta_pow_self, one_pow, one_mul, pow_mul,
        tetraZeta_pow_third k hk]
    rw [h1, h2]
    linear_combination tetraZeta k ^ ((3 * l + 1) * (s + 1)) * tetraOmega3_sq_add_add_one
  have hsum_m2 (l : ℕ) :
      tetraZeta k ^ ((3 * l + 2) * (s + 1)) +
        tetraZeta k ^ ((3 * l + 2) * (3 ^ (k - 1) + (s + 1))) +
        tetraZeta k ^ ((3 * l + 2) * (2 * 3 ^ (k - 1) + (s + 1))) = 0 := by
    have h1 : tetraZeta k ^ ((3 * l + 2) * (3 ^ (k - 1) + (s + 1))) =
        tetraOmega3 ^ 2 * tetraZeta k ^ ((3 * l + 2) * (s + 1)) := by
      rw [mul_add, pow_add, show (3 * l + 2) * 3 ^ (k - 1) = 3 ^ k * l + 3 ^ (k - 1) * 2 by
        rw [← h3k]; ring, pow_add, pow_mul, tetraZeta_pow_self, one_pow, one_mul, pow_mul,
        tetraZeta_pow_third k hk]
    have h2 : tetraZeta k ^ ((3 * l + 2) * (2 * 3 ^ (k - 1) + (s + 1))) =
        tetraOmega3 * tetraZeta k ^ ((3 * l + 2) * (s + 1)) := by
      rw [mul_add, pow_add, show (3 * l + 2) * (2 * 3 ^ (k - 1)) =
        3 ^ k * (2 * l + 1) + 3 ^ (k - 1) by rw [← h3k]; ring,
        pow_add, pow_mul, tetraZeta_pow_self, one_pow, one_mul, tetraZeta_pow_third k hk]
    rw [h1, h2]
    linear_combination tetraZeta k ^ ((3 * l + 2) * (s + 1)) * tetraOmega3_sq_add_add_one
  refine tetraRho_character_eq_of_conjClasses hk _ _ fun t l ↦ ?_
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := character_tetraRho_reps k hk 1 l
  obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := character_tetraVarsigma_reps k hk s l
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := character_tetraRho_reps k hk (s + 1) l
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := character_tetraRho_reps k hk (3 ^ (k - 1) + (s + 1)) l
  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ :=
    character_tetraRho_reps k hk (2 * 3 ^ (k - 1) + (s + 1)) l
  rw [character_tprod_apply, character_prod_apply, character_prod_apply]
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by fin_cases t <;> simp
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [b0, v0, r0, p0, q0, mul_one]
    have hp' : tetraZeta k ^ (3 * l.val * (3 ^ (k - 1) + (s + 1))) =
        tetraZeta k ^ (3 * l.val * (s + 1)) := by
      rw [mul_add, pow_add, show 3 * l.val * 3 ^ (k - 1) = 3 * l.val * (1 * 3 ^ (k - 1)) by ring,
        hzeta_shift, one_mul]
    have hq' : tetraZeta k ^ (3 * l.val * (2 * 3 ^ (k - 1) + (s + 1))) =
        tetraZeta k ^ (3 * l.val * (s + 1)) := by
      rw [mul_add, pow_add, hzeta_shift, one_mul]
    rw [hp', hq', mul_add, pow_add]; ring
  · rw [b1, v1, r1, p1, q1, mul_one]
    have hp' : tetraZeta k ^ (3 * l.val * (3 ^ (k - 1) + (s + 1))) =
        tetraZeta k ^ (3 * l.val * (s + 1)) := by
      rw [mul_add, pow_add, show 3 * l.val * 3 ^ (k - 1) = 3 * l.val * (1 * 3 ^ (k - 1)) by ring,
        hzeta_shift, one_mul]
    have hq' : tetraZeta k ^ (3 * l.val * (2 * 3 ^ (k - 1) + (s + 1))) =
        tetraZeta k ^ (3 * l.val * (s + 1)) := by
      rw [mul_add, pow_add, hzeta_shift, one_mul]
    rw [hp', hq', mul_add, pow_add]; ring
  · rw [b2, v2, r2, p2, q2, mul_zero]
    linear_combination hsum_m1 l.val
  · rw [b3, v3, r3, p3, q3, mul_zero]
    linear_combination hsum_m2 l.val
  · rw [b4, v4, r4, p4, q4, mul_zero]
    linear_combination -(hsum_m1 l.val)
  · rw [b5, v5, r5, p5, q5, mul_zero]
    linear_combination -(hsum_m2 l.val)
  · rw [b6, v6, r6, p6, q6]; ring

private lemma tetraAlpha_mod_character (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    (tetraAlpha k j).character = (tetraAlpha k (j % 3 ^ k)).character := by
  refine tetraRho_character_eq_of_conjClasses hk _ _ fun t l ↦ ?_
  have hpow (m : ℕ) : tetraZeta k ^ (m % 3 ^ k) = tetraZeta k ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m (3 ^ k), pow_add, pow_mul, tetraZeta_pow_self, one_pow,
      mul_one]
  have hm (r : ℕ) : tetraZeta k ^ (r * (j % 3 ^ k)) = tetraZeta k ^ (r * j) := by
    rw [← hpow (r * (j % 3 ^ k)), Nat.mul_mod_mod, hpow]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := (tetra_character_table k hk j 0 l).1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := (tetra_character_table k hk (j % 3 ^ k) 0 l).1
  rw [← tetraChi_def k j, ← tetraChi_def k (j % 3 ^ k)]
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by fin_cases t <;> simp
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [a0, b0, hm]
  · rw [a1, b1, hm]
  · rw [a2, b2, hm]
  · rw [a3, b3, hm]
  · rw [a4, b4, hm]
  · rw [a5, b5, hm]
  · rw [a6, b6, hm]

private lemma tetraRho_mod_character (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    (tetraRho k hk j).character = (tetraRho k hk (j % 3 ^ k)).character := by
  refine tetraRho_character_eq_of_conjClasses hk _ _ fun t l ↦ ?_
  have hpow (m : ℕ) : tetraZeta k ^ (m % 3 ^ k) = tetraZeta k ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m (3 ^ k), pow_add, pow_mul, tetraZeta_pow_self, one_pow,
      mul_one]
  have hm (r : ℕ) : tetraZeta k ^ (r * (j % 3 ^ k)) = tetraZeta k ^ (r * j) := by
    rw [← hpow (r * (j % 3 ^ k)), Nat.mul_mod_mod, hpow]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := character_tetraRho_reps k hk j l
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := character_tetraRho_reps k hk (j % 3 ^ k) l
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by fin_cases t <;> simp
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [b0, c0, hm]
  · rw [b1, c1, hm]
  · rw [b2, c2, hm]
  · rw [b3, c3, hm]
  · rw [b4, c4, hm]
  · rw [b5, c5, hm]
  · rw [b6, c6]

private lemma tetraVarsigma_mod_character (k : ℕ) (hk : 1 ≤ k) (s : ℕ) :
    (tetraVarsigma k hk s).character = (tetraVarsigma k hk (s % 3 ^ (k - 1))).character := by
  refine tetraRho_character_eq_of_conjClasses hk _ _ fun t l ↦ ?_
  have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hpow (a : ℕ) : tetraZeta k ^ (3 * a * s) = tetraZeta k ^ (3 * a * (s % 3 ^ (k - 1))) := by
    conv_lhs => rw [← Nat.div_add_mod s (3 ^ (k - 1))]
    rw [mul_add, pow_add, show 3 * a * (3 ^ (k - 1) * (s / 3 ^ (k - 1))) =
      3 ^ k * (a * (s / 3 ^ (k - 1))) by rw [← h3k]; ring,
      pow_mul, tetraZeta_pow_self, one_pow, one_mul]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := character_tetraVarsigma_reps k hk s l
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := character_tetraVarsigma_reps k hk (s % 3 ^ (k - 1)) l
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by fin_cases t <;> simp
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [b0, c0, hpow]
  · rw [b1, c1, hpow]
  · rw [b2, c2]
  · rw [b3, c3]
  · rw [b4, c4]
  · rw [b5, c5]
  · rw [b6, c6, hpow]

/-- Vertices of the McKay quiver $Q_{\varrho_1}(P'_{8\cdot 3^k})$: $\alpha_j$ (`oneDim`),
$\varrho_j$ (`twoDim`), and $\varsigma_s$ (`threeDim`). -/
inductive TetraSmallVertex (k : ℕ) : Type
  | oneDim (j : Fin (3 ^ k))
  | twoDim (j : Fin (3 ^ k))
  | threeDim (s : Fin (3 ^ (k - 1)))
  deriving DecidableEq

/-- Canonical equivalence from `TetraSmallVertex k` to
`Fin (3 ^ k) ⊕ Fin (3 ^ k) ⊕ Fin (3 ^ (k - 1))`. -/
def tetraSmallVertexEquivSum (k : ℕ) :
    TetraSmallVertex k ≃ Fin (3 ^ k) ⊕ Fin (3 ^ k) ⊕ Fin (3 ^ (k - 1)) where
  toFun
    | .oneDim j => .inl j
    | .twoDim j => .inr (.inl j)
    | .threeDim s => .inr (.inr s)
  invFun
    | .inl j => .oneDim j
    | .inr (.inl j) => .twoDim j
    | .inr (.inr s) => .threeDim s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

@[simp] theorem tetraSmallVertexEquivSum_oneDim (k : ℕ) (j : Fin (3 ^ k)) :
    tetraSmallVertexEquivSum k (.oneDim j) = .inl j := by rfl

@[simp] theorem tetraSmallVertexEquivSum_twoDim (k : ℕ) (j : Fin (3 ^ k)) :
    tetraSmallVertexEquivSum k (.twoDim j) = .inr (.inl j) := by rfl

@[simp] theorem tetraSmallVertexEquivSum_threeDim (k : ℕ) (s : Fin (3 ^ (k - 1))) :
    tetraSmallVertexEquivSum k (.threeDim s) = .inr (.inr s) := by rfl

/-- Explicit adjacency predicate for $Q_{\varrho_1}(P'_{8\cdot 3^k})$ matching Section 6.3
`mq:P83k`. -/
@[expose] def tetraSmallAdj (k : ℕ) (u v : TetraSmallVertex k) : Prop :=
  match u with
  | .oneDim i =>
    v = .twoDim ⟨(i.val + 1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩
  | .twoDim i =>
    v = .oneDim ⟨(i.val + 1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩ ∨
    v = .threeDim ⟨(i.val + 1) % 3 ^ (k - 1), Nat.mod_lt _ (by positivity)⟩
  | .threeDim s =>
    v = .twoDim ⟨(s.val + 1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩ ∨
    v = .twoDim ⟨(3 ^ (k - 1) + (s.val + 1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩ ∨
    v = .twoDim ⟨(2 * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩

theorem tetraSmallAdj_oneDim (k : ℕ) (i : Fin (3 ^ k)) (v : TetraSmallVertex k) :
    tetraSmallAdj k (.oneDim i) v ↔
      v = .twoDim ⟨(i.val + 1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩ := Iff.rfl

theorem tetraSmallAdj_twoDim (k : ℕ) (i : Fin (3 ^ k)) (v : TetraSmallVertex k) :
    tetraSmallAdj k (.twoDim i) v ↔
      v = .oneDim ⟨(i.val + 1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩ ∨
      v = .threeDim ⟨(i.val + 1) % 3 ^ (k - 1), Nat.mod_lt _ (by positivity)⟩ := Iff.rfl

theorem tetraSmallAdj_threeDim (k : ℕ) (s : Fin (3 ^ (k - 1))) (v : TetraSmallVertex k) :
    tetraSmallAdj k (.threeDim s) v ↔
      v = .twoDim ⟨(s.val + 1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩ ∨
      v = .twoDim ⟨(3 ^ (k - 1) + (s.val + 1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩ ∨
      v = .twoDim ⟨(2 * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩ :=
  Iff.rfl

instance instDecidableTetraSmallAdj (k : ℕ) (u v : TetraSmallVertex k) :
    Decidable (tetraSmallAdj k u v) := by
  cases u <;> simp only [tetraSmallAdj] <;> infer_instance

/-- Directed quiver structure on `TetraSmallVertex k` with simple edges given by `tetraSmallAdj`. -/
instance instQuiverTetraSmallVertex (k : ℕ) : Quiver.{0} (TetraSmallVertex k) where
  Hom u v := Fin (if tetraSmallAdj k u v then 1 else 0)

/-- Exact McKay multiplicities of $P'_{8\cdot 3^k}$ relative to $\varrho_1$ match
`tetraSmallAdj`. -/
theorem mckayMultiplicity_tetraRho_eq_ite (k : ℕ) (hk : 1 ≤ k) (u v : TetraSmallVertex k) :
    (tetraRho k hk 1).mckayMultiplicity
        (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k u))
        (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k v)) =
      if tetraSmallAdj k u v then 1 else 0 := by
  classical
  have ha (j : ℕ) : (tetraAlpha k j).character =
      (tetraIrreducibleCharactersEquiv k hk
        (tetraSmallVertexEquivSum k (.oneDim ⟨j % 3 ^ k, Nat.mod_lt _ (by positivity)⟩))).1 := by
    simpa using tetraAlpha_mod_character k hk j
  have hr (j : ℕ) : (tetraRho k hk j).character =
      (tetraIrreducibleCharactersEquiv k hk
        (tetraSmallVertexEquivSum k (.twoDim ⟨j % 3 ^ k, Nat.mod_lt _ (by positivity)⟩))).1 := by
    simpa using tetraRho_mod_character k hk j
  have hs (s : ℕ) : (tetraVarsigma k hk s).character =
      (tetraIrreducibleCharactersEquiv k hk
        (tetraSmallVertexEquivSum k
          (.threeDim ⟨s % 3 ^ (k - 1), Nat.mod_lt _ (by positivity)⟩))).1 := by
    simpa using tetraVarsigma_mod_character k hk s
  rcases u with i | i | s
  · have hmul : ∀ g : TetraPresented k,
        (tetraRho k hk 1).character g *
          (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k (.oneDim i))).1 g =
          (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k
            (.twoDim ⟨(i.val + 1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩))).1 g := by
      intro g
      have h1 := congrFun (Representation.char_iso (tetraNat_tprod_alpha_equiv k hk i.val).some) g
      have h2 := congrFun (hr (i.val + 1)) g
      rw [tetraSmallVertexEquivSum_oneDim, tetraIrreducibleCharactersEquiv_inl]
      rw [Representation.char_tensor] at h1
      exact h1.trans h2
    rw [mckayMult_of_char_eq_one _ _ _ _ hmul]
    simp only [tetraSmallAdj, (tetraIrreducibleCharactersEquiv k hk).injective.eq_iff,
      (tetraSmallVertexEquivSum k).injective.eq_iff]
  · let a1 : TetraSmallVertex k := .oneDim ⟨(i.val + 1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩
    let c2 : TetraSmallVertex k :=
      .threeDim ⟨(i.val + 1) % 3 ^ (k - 1), Nat.mod_lt _ (by positivity)⟩
    have hmul : ∀ g : TetraPresented k,
        (tetraRho k hk 1).character g *
          (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k (.twoDim i))).1 g =
          (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k a1)).1 g +
          (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k c2)).1 g := by
      intro g
      have h1 := congrFun (Representation.char_iso (tetraNat_tprod_rho_equiv k hk i.val).some) g
      have ha1 := congrFun (ha (i.val + 1)) g
      have hc2 := congrFun (hs (i.val + 1)) g
      simp only [Representation.char_tensor, Representation.char_prod, Pi.mul_apply] at h1
      rw [tetraSmallVertexEquivSum_twoDim, tetraIrreducibleCharactersEquiv_inr_inl]
      dsimp only [a1, c2]
      rw [h1, ha1, hc2]
    rw [mckayMult_of_char_eq_add _ _ _ _ _ hmul]
    simp only [tetraSmallAdj, (tetraIrreducibleCharactersEquiv k hk).injective.eq_iff,
      (tetraSmallVertexEquivSum k).injective.eq_iff]
    change (if v = a1 then 1 else 0) + (if v = c2 then 1 else 0) =
      if v = a1 ∨ v = c2 then 1 else 0
    have hne : a1 ≠ c2 := fun h ↦ by dsimp only [a1, c2] at h; cases h
    by_cases h1 : v = a1 <;> by_cases h2 : v = c2 <;> simp_all
  · let b1 : TetraSmallVertex k :=
      .twoDim ⟨(s.val + 1) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩
    let b2 : TetraSmallVertex k :=
      .twoDim ⟨(3 ^ (k - 1) + (s.val + 1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩
    let b3 : TetraSmallVertex k :=
      .twoDim ⟨(2 * 3 ^ (k - 1) + (s.val + 1)) % 3 ^ k, Nat.mod_lt _ (by positivity)⟩
    have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hne12 : b1 ≠ b2 := fun h ↦ by
      have hv := congrArg (fun x ↦ match x with | .twoDim j => j.val | _ => 0) h
      dsimp [b1, b2] at hv
      have hs1 : s.val + 1 ≤ 3 ^ (k - 1) := s.isLt
      have hlt1 : s.val + 1 < 3 ^ k := by omega
      have hlt2 : 3 ^ (k - 1) + (s.val + 1) < 3 ^ k := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      have : 0 < 3 ^ (k - 1) := by positivity
      omega
    have hne13 : b1 ≠ b3 := fun h ↦ by
      have hv := congrArg (fun x ↦ match x with | .twoDim j => j.val | _ => 0) h
      dsimp [b1, b3] at hv
      have hs1 : s.val + 1 ≤ 3 ^ (k - 1) := s.isLt
      have hlt1 : s.val + 1 < 3 ^ k := by omega
      have hlt3 : 2 * 3 ^ (k - 1) + (s.val + 1) ≤ 3 ^ k := by omega
      rcases lt_or_eq_of_le hlt3 with hlt3' | heq3
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt3'] at hv
        have : 0 < 3 ^ (k - 1) := by positivity
        omega
      · rw [heq3, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hv; omega
    have hne23 : b2 ≠ b3 := fun h ↦ by
      have hv := congrArg (fun x ↦ match x with | .twoDim j => j.val | _ => 0) h
      dsimp [b2, b3] at hv
      have hs1 : s.val + 1 ≤ 3 ^ (k - 1) := s.isLt
      have hlt2 : 3 ^ (k - 1) + (s.val + 1) < 3 ^ k := by omega
      have hlt3 : 2 * 3 ^ (k - 1) + (s.val + 1) ≤ 3 ^ k := by omega
      rcases lt_or_eq_of_le hlt3 with hlt3' | heq3
      · rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3'] at hv
        have : 0 < 3 ^ (k - 1) := by positivity
        omega
      · rw [heq3, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hv
        have : 0 < 3 ^ (k - 1) := by positivity
        omega
    have hmul : ∀ g : TetraPresented k,
        (tetraRho k hk 1).character g *
          (tetraIrreducibleCharactersEquiv k hk
            (tetraSmallVertexEquivSum k (.threeDim s))).1 g =
          (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k b1)).1 g +
          (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k b2)).1 g +
          (tetraIrreducibleCharactersEquiv k hk (tetraSmallVertexEquivSum k b3)).1 g := by
      intro g
      have h1 :=
        congrFun (Representation.char_iso (tetraNat_tprod_varsigma_equiv k hk s.val).some) g
      have hb1 := congrFun (hr (s.val + 1)) g
      have hb2 := congrFun (hr (3 ^ (k - 1) + (s.val + 1))) g
      have hb3 := congrFun (hr (2 * 3 ^ (k - 1) + (s.val + 1))) g
      simp only [Representation.char_tensor, Representation.char_prod, Pi.mul_apply] at h1
      rw [tetraSmallVertexEquivSum_threeDim, tetraIrreducibleCharactersEquiv_inr_inr]
      dsimp only [b1, b2, b3]
      rw [h1, hb1, hb2, hb3, add_assoc]
    rw [mckayMult_of_char_eq_add3 _ _ _ _ _ _ hmul]
    simp only [tetraSmallAdj, (tetraIrreducibleCharactersEquiv k hk).injective.eq_iff,
      (tetraSmallVertexEquivSum k).injective.eq_iff]
    change (if v = b1 then 1 else 0) + (if v = b2 then 1 else 0) +
        (if v = b3 then 1 else 0) =
      if v = b1 ∨ v = b2 ∨ v = b3 then 1 else 0
    by_cases h1 : v = b1 <;> by_cases h2 : v = b2 <;> by_cases h3 : v = b3 <;>
      simp_all

/-- Explicit `Quiver.Equiv` between `McKayQuiver (tetraRho k hk 1)` and `TetraSmallVertex k` for
`1 ≤ k`. -/
noncomputable def tetraNatRepMcKayQuiverEquiv (k : ℕ) (hk : 1 ≤ k) :
    Quiver.Equiv (Representation.McKayQuiver (tetraRho k hk 1)) (TetraSmallVertex k) :=
  Representation.McKayQuiver.quiverEquivOfEquiv (tetraRho k hk 1)
    ((tetraSmallVertexEquivSum k).trans (tetraIrreducibleCharactersEquiv k hk))
    fun u v ↦ finCongr <| by
      rw [← mckayMultiplicity_tetraRho_eq_ite k hk u v]
      rfl

/-- Figure 4 (`fig:MQ:P3.2`): $P'_{8\cdot 3^2}$ has $21$ vertices ($9 + 9 + 3$) and explicit
shifts $\varsigma_s \to \varrho_{s+1}, \varrho_{s+4}, \varrho_{s+7}$ mod $9$. -/
theorem fig4_tetrahedral_3_2_summary :
    Nat.card (TetraSmallVertex 2) = 21 ∧
    Nonempty (Quiver.Equiv (Representation.McKayQuiver (tetraRho 2 (by decide) 1))
      (TetraSmallVertex 2)) ∧
    (∀ s : Fin 3,
      tetraSmallAdj 2 (.threeDim s) (.twoDim ⟨(s.val + 1) % 9, Nat.mod_lt _ (by decide)⟩) ∧
      tetraSmallAdj 2 (.threeDim s) (.twoDim ⟨(s.val + 4) % 9, Nat.mod_lt _ (by decide)⟩) ∧
      tetraSmallAdj 2 (.threeDim s) (.twoDim ⟨(s.val + 7) % 9, Nat.mod_lt _ (by decide)⟩)) := by
  refine ⟨?_, ⟨tetraNatRepMcKayQuiverEquiv 2 (by decide)⟩, fun s ↦ ?_⟩
  · simp [Nat.card_congr (tetraSmallVertexEquivSum 2)]
  · simp [tetraSmallAdj]
    omega

end TetrahedralQuiver

end Papers.arxiv_2507_23171
