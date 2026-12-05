module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangyang Meng, Yuting Yang, "Connectivity
   of $p$-subgroup posets with irreducible characters", arXiv:2512.22410,
   https://arxiv.org/abs/2512.22410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22410.TheoremAB
public import Papers.arxiv_2512_22410.PGroupLemmas
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Perm.Fin

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Proof-Step Counterexamples and Non-Vacuity Witnesses

This module supplies compiling genuine-carrier counterexamples to proof-step discrepancies
identified in Hangyang Meng and Yuting Yang, *Connectivity of $p$-subgroup posets with
irreducible characters* (`arXiv:2512.22410`), together with concrete non-vacuity witnesses for
Theorems A and B. All results are proved under standard Lean axioms.

## Main declarations

* `errata_frattini_proof_not_le_trivial`, `errata_frattini_proof_not_homotopyEquiv`:
  counterexamples on $D_8 = \mathrm{DihedralGroup}\ 4$ ($p = 2$) showing that in the non-abelian
  case of Lemma 9, a nontrivial linear character of $G$ lies over $1_N$
  without satisfying $(G, \psi) \le (G, 1_G)$, and that $\Gamma_{2,1}(D_8)$ is not poset
  homotopy-equivalent to $\Gamma_2(\Phi(D_8))$.
* `errata_direct_product_restriction_not_eq`: counterexample on $C_2 \times D_8$ showing that
  $(\varphi \times \psi)_A = \psi(1)\varphi \ne \varphi$ when $\psi$ is non-linear.
* `errata_theoremC_proof_K2H1_nonabelian`: counterexample on the wreath product
  $(C_4 \times C_4) \rtimes C_2$ of order $2^5$ satisfying all standing and local hypotheses of
  the $I = 1$ branch of Theorem C (including $H \cap K \ne 1$ for every subgroup $K$ of order
  $4$) where $K_2$ and $H_1 = K_1 \cap H$ are abelian yet $K_2 \sqcup H_1$ is non-abelian.
* `theoremA_witness_elemAbelian_two_three`, `theoremB_witness_symm_three_p3`,
  `theoremB_witness_symm_three_p2`: concrete non-vacuity witnesses for Theorems A and B.

## Source correspondence

* Section 2 (line 221): `errata_direct_product_restriction_not_eq`.
* Section 4, Lemma 9 (lines 456–459):
  `errata_frattini_proof_not_le_trivial`, `errata_frattini_proof_not_homotopyEquiv`.
* Section 4, Proof of Theorem C (lines 521–522):
  `errata_theoremC_proof_K2H1_nonabelian`.
* Sections 1–3, Theorems A and B:
  `theoremA_witness_elemAbelian_two_three`, `theoremB_witness_symm_three_p3`,
  `theoremB_witness_symm_three_p2`.

## Formalization notes

See `README.md#formalization-notes` for full prose accounts of the three proof-step
counterexamples formalized here.
-/

public section

namespace Papers.arxiv_2512_22410

/-! ### 1. Counterexamples for the Non-Abelian Case of the Frattini Lemma on $D_8$ -/

section FrattiniCounterexamples

private def boolSign (b : Bool) : ℂˣ :=
  if b then -1 else 1

private theorem boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod4_two_mul_eq_zero {x : ZMod 4} (h : 2 * x = 0) : x = 0 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact absurd h (by decide)
  · exact Or.inr rfl
  · exact absurd h (by decide)

private def d8Parity : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private theorem zmod4_parity_eq_zero {x : ZMod 4} (h : d8Parity x = 0) : x = 0 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact absurd h (by decide)
  · exact Or.inr rfl
  · exact absurd h (by decide)

private def d8RotSign (b : Bool) (i : ZMod 4) : ℂˣ :=
  if d8Parity i = 0 then 1 else boolSign b

private theorem d8RotSign_add (b : Bool) (i j : ZMod 4) :
    d8RotSign b (i + j) = d8RotSign b i * d8RotSign b j := by
  have hp : d8Parity (i + j) = d8Parity i + d8Parity j := map_add d8Parity i j
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  dsimp only [d8RotSign]
  rw [hp]
  rcases zmod2_eq_zero_or_one (d8Parity i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (d8Parity j) with hy | hy <;>
    rw [hx, hy]
  · simp
  · simp [h10]
  · simp [h10]
  · simp [h10, h11, boolSign_sq]

private theorem d8RotSign_sub (b : Bool) (i j : ZMod 4) :
    d8RotSign b (j - i) = d8RotSign b i * d8RotSign b j := by
  have hp : d8Parity (j - i) = d8Parity j - d8Parity i := map_sub d8Parity j i
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  dsimp only [d8RotSign]
  rw [hp]
  rcases zmod2_eq_zero_or_one (d8Parity i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (d8Parity j) with hy | hy <;>
    rw [hx, hy]
  · simp
  · simp [h10]
  · simp [h10, h01]
  · simp [h10, boolSign_sq]

private def d8LinHom (br bs : Bool) : DihedralGroup 4 →* ℂˣ where
  toFun
    | .r i => d8RotSign br i
    | .sr i => boolSign bs * d8RotSign br i
  map_one' := by
    change d8RotSign br 0 = 1
    simp [d8RotSign, d8Parity]
  map_mul' x y := by
    cases x with
    | r i =>
      cases y with
      | r j => exact d8RotSign_add br i j
      | sr j =>
        change boolSign bs * d8RotSign br (j - i) =
          d8RotSign br i * (boolSign bs * d8RotSign br j)
        rw [d8RotSign_sub, mul_left_comm]
    | sr i =>
      cases y with
      | r j =>
        change boolSign bs * d8RotSign br (i + j) =
          (boolSign bs * d8RotSign br i) * d8RotSign br j
        rw [d8RotSign_add, mul_assoc]
      | sr j =>
        change d8RotSign br (j - i) =
          (boolSign bs * d8RotSign br i) * (boolSign bs * d8RotSign br j)
        rw [d8RotSign_sub, mul_mul_mul_comm, boolSign_sq, one_mul]

private noncomputable def d8LinIrred (br bs : Bool) :
    TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup (DihedralGroup 4)) :=
  let φ : (⊤ : Subgroup (DihedralGroup 4)) →* ℂˣ :=
    (d8LinHom br bs).comp (Subgroup.topEquiv (G := DihedralGroup 4)).toMonoidHom
  ⟨(Representation.ofLinearCharacter φ).character,
    TauCeti.character_mem_irreducibleCharacters (Representation.ofLinearCharacter φ)⟩

private theorem d8LinIrred_apply (br bs : Bool) (g : (⊤ : Subgroup (DihedralGroup 4))) :
    (d8LinIrred br bs).1 g = (d8LinHom br bs g.1 : ℂ) :=
  Representation.char_ofLinearCharacter _ g

private theorem d8_natCard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
  rw [DihedralGroup.nat_card]
  norm_num

private theorem d8_frattini_le_center :
    frattini (DihedralGroup 4) ≤ Subgroup.center (DihedralGroup 4) := by
  rw [frattini_dihedralGroup_four,
    DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide)]
  rfl

private theorem d8_frattini_comm :
    ∀ z ∈ frattini (DihedralGroup 4), ∀ g ∈ (⊤ : Subgroup (DihedralGroup 4)), Commute z g :=
  fun _ hz g _ => (Subgroup.mem_center_iff.mp (d8_frattini_le_center hz) g).symm

private theorem d8_restrict_linIrred_frattini (br bs : Bool) :
    restrictIrredChar (le_top : frattini (DihedralGroup 4) ≤ ⊤) (d8LinIrred br bs) =
      irredCharToClassFun (trivialIrredChar (frattini (DihedralGroup 4))) := by
  ext ⟨_, hz⟩
  rw [restrictIrredChar_apply, irredCharToClassFun_apply, trivialIrredChar_apply, d8LinIrred_apply]
  rw [frattini_dihedralGroup_four] at hz
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  rw [map_zpow]
  have hr2 : d8LinHom br bs (DihedralGroup.r 2) = 1 := by
    change d8RotSign br 2 = 1
    have h2 : d8Parity 2 = 0 := by decide
    simp [d8RotSign, h2]
  rw [hr2, one_zpow, Units.val_one]

private def d8TopElem : S_pe (DihedralGroup 4) 2 1 :=
  ⟨⊤, IsPGroup.isPGroup_two_dihedralGroup_four.to_subgroup ⊤, by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, d8_natCard]; decide⟩

private theorem gamma_eq_of_le_of_subgroup_eq {G : Type*} [Group G] [Finite G] {p e : ℕ}
    {x y : Gamma_pe G p e} (hxy : x ≤ y) (hsub : x.subgroup = y.subgroup) : x = y := by
  rcases x with ⟨Hx, φ⟩
  rcases y with ⟨Hy, ψ⟩
  dsimp only at hsub
  subst hsub
  rcases hxy with ⟨hle, hne⟩
  have hres : restrictIrredChar hle ψ = irredCharToClassFun ψ := by
    ext a; rw [restrictIrredChar_apply, irredCharToClassFun_apply]
  classical
  rw [hres, charInnerProd_irred_eq_ite] at hne
  by_cases h : φ = ψ
  · subst h; rfl
  · simp [h] at hne

/-- Counterexample on `DihedralGroup 4` (`p = 2`) showing that a nontrivial linear character of a
non-abelian group of order `p ^ 3` lies over the trivial character of the Frattini subgroup without
lying below the trivial character of the whole group in `Γ_{p,1}(G)`. -/
theorem errata_frattini_proof_not_le_trivial :
    Nat.card (DihedralGroup 4) = 2 ^ 3 ∧
    ¬ IsMulCommutative (DihedralGroup 4) ∧
    Nat.card ↥(frattini (DihedralGroup 4)) = 2 ∧
    ∃ (x : Gamma_pe (DihedralGroup 4) 2 1) (hN : frattini (DihedralGroup 4) ≤ x.subgroup.1),
      x.subgroup.1 = ⊤ ∧
      restrictIrredChar hN x.char =
        irredCharToClassFun (trivialIrredChar (frattini (DihedralGroup 4))) ∧
      ¬ (x ≤ ⟨x.subgroup, trivialIrredChar x.subgroup.1⟩) := by
  refine ⟨d8_natCard, IsPGroup.not_isMulCommutative_dihedralGroup_four,
    natCard_frattini_dihedralGroup_four,
    ⟨d8TopElem, d8LinIrred true false⟩, le_top, rfl,
    d8_restrict_linIrred_frattini true false, ?_⟩
  intro hle
  have heq := gamma_eq_of_le_of_subgroup_eq hle rfl
  have hchar_eq : d8LinIrred true false = trivialIrredChar (⊤ : Subgroup (DihedralGroup 4)) := by
    injection heq
  have hchar := congrFun (congrArg Subtype.val hchar_eq) ⟨DihedralGroup.r 1, trivial⟩
  rw [d8LinIrred_apply, trivialIrredChar_apply] at hchar
  have hval : (d8LinHom true false (DihedralGroup.r 1) : ℂ) = -1 := by
    change (d8RotSign true 1 : ℂ) = -1
    have hp1 : d8Parity 1 ≠ 0 := by decide
    simp [d8RotSign, hp1, boolSign]
  rw [hval] at hchar
  norm_num at hchar

/-! ### 1b. Non-Existence of a Poset Homotopy Equivalence `Γ_{2,1}(D_8) ≃ Γ_2(Φ(D_8))` -/

private theorem posetHomotopic_id_fixes_on_bipartite {P : Type*} [PartialOrder P]
    {A B : Set P}
    (hclosed : ∀ x ∈ A ∪ B, ∀ y : P, (x ≤ y ∨ y ≤ x) → y ∈ A ∪ B)
    (hmin : ∀ a ∈ A, ∀ y : P, y ≤ a → y = a)
    (hmax : ∀ b ∈ B, ∀ y : P, b ≤ y → y = b)
    (hbelow : ∀ b ∈ B, ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ a₁ ≤ b ∧ a₂ ≤ b)
    (habove : ∀ a ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ a ≤ b₁ ∧ a ≤ b₂)
    {h : P →o P} (hh : PosetHomotopic h OrderHom.id) :
    ∀ x ∈ A ∪ B, h x = x := by
  have hdown : ∀ f g : P →o P, f ≤ g → (∀ x ∈ A ∪ B, g x = x) → ∀ x ∈ A ∪ B, f x = x := by
    intro f g hfg hg x hx
    rcases hx with ha | hb
    · exact hmin x ha (f x) (le_of_le_of_eq (hfg x) (hg x (Or.inl ha)))
    · have hfb_le : f x ≤ x := le_of_le_of_eq (hfg x) (hg x (Or.inr hb))
      have hfb_mem : f x ∈ A ∪ B := hclosed x (Or.inr hb) (f x) (Or.inr hfb_le)
      rcases hfb_mem with hfbA | hfbB
      · obtain ⟨a₁, ha₁, a₂, ha₂, hne, h1, h2⟩ := hbelow x hb
        have hfa₁ : f a₁ = a₁ := hmin a₁ ha₁ (f a₁) (le_of_le_of_eq (hfg a₁) (hg a₁ (Or.inl ha₁)))
        have hfa₂ : f a₂ = a₂ := hmin a₂ ha₂ (f a₂) (le_of_le_of_eq (hfg a₂) (hg a₂ (Or.inl ha₂)))
        have heq1 : a₁ = f x := hmin (f x) hfbA a₁ (hfa₁ ▸ f.monotone h1)
        have heq2 : a₂ = f x := hmin (f x) hfbA a₂ (hfa₂ ▸ f.monotone h2)
        exact (hne (heq1.trans heq2.symm)).elim
      · exact (hmax (f x) hfbB x hfb_le).symm
  have hup : ∀ f g : P →o P, f ≤ g → (∀ x ∈ A ∪ B, f x = x) → ∀ x ∈ A ∪ B, g x = x := by
    intro f g hfg hf x hx
    rcases hx with ha | hb
    · have hle_ga : x ≤ g x := le_of_eq_of_le (hf x (Or.inl ha)).symm (hfg x)
      have hga_mem : g x ∈ A ∪ B := hclosed x (Or.inl ha) (g x) (Or.inl hle_ga)
      rcases hga_mem with hgaA | hgaB
      · exact (hmin (g x) hgaA x hle_ga).symm
      · obtain ⟨b₁, hb₁, b₂, hb₂, hne, h1, h2⟩ := habove x ha
        have hgb₁ : g b₁ = b₁ :=
          hmax b₁ hb₁ (g b₁) (le_of_eq_of_le (hf b₁ (Or.inr hb₁)).symm (hfg b₁))
        have hgb₂ : g b₂ = b₂ :=
          hmax b₂ hb₂ (g b₂) (le_of_eq_of_le (hf b₂ (Or.inr hb₂)).symm (hfg b₂))
        have heq1 : b₁ = g x := hmax (g x) hgaB b₁ (hgb₁ ▸ g.monotone h1)
        have heq2 : b₂ = g x := hmax (g x) hgaB b₂ (hgb₂ ▸ g.monotone h2)
        exact (hne (heq1.trans heq2.symm)).elim
    · exact hmax x hb (g x) (le_of_eq_of_le (hf x (Or.inr hb)).symm (hfg x))
  have hiff : (∀ x ∈ A ∪ B, h x = x) ↔ ∀ x ∈ A ∪ B, (OrderHom.id : P →o P) x = x := by
    refine posetCompRel_ind
      (P := fun f g : P →o P => (∀ x ∈ A ∪ B, f x = x) ↔ ∀ x ∈ A ∪ B, g x = x)
      (fun f g hfg => ⟨hup f g hfg, hdown f g hfg⟩)
      (fun _ => Iff.rfl) (fun _ _ ih => ih.symm) (fun _ _ _ ih1 ih2 => ih1.trans ih2)
      ((posetHomotopic_def _ _).mp hh)
  exact hiff.mpr fun _ _ => rfl

private theorem d8_sPe_card_four_or_top (K : S_pe (DihedralGroup 4) 2 1) :
    Nat.card ↥K.1 = 4 ∨ K.1 = ⊤ := by
  have hdvd : Nat.card ↥K.1 ∣ 8 := by
    have h := Subgroup.card_subgroup_dvd_card K.1
    rwa [d8_natCard] at h
  have hgt : 2 < Nat.card ↥K.1 := by simpa using K.2.2
  have hcases : Nat.card ↥K.1 = 4 ∨ Nat.card ↥K.1 = 8 := by
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card ↥K.1 ∣ 2 ^ 3 from hdvd)
    rw [hm] at hgt ⊢
    have hle : m ≤ 3 := by
      have : 2 ^ m ≤ 2 ^ 3 := Nat.le_of_dvd (by decide) (hm ▸ hdvd)
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
    have hge : 2 ≤ m := by
      by_contra hlt
      interval_cases m <;> omega
    interval_cases m
    · left; norm_num
    · right; norm_num
  rcases hcases with h4 | h8
  · exact Or.inl h4
  · right
    have hidx : K.1.index = 1 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8)
      (by have := K.1.index_mul_card; rw [h8, d8_natCard] at this; linarith)
    exact Subgroup.index_eq_one.mp hidx

private theorem d8_frattini_le_sPe (K : S_pe (DihedralGroup 4) 2 1) :
    frattini (DihedralGroup 4) ≤ K.1 := by
  rcases d8_sPe_card_four_or_top K with h4 | htop
  · refine frattini_le_coatom ⟨fun ht => ?_, fun L hKL => ?_⟩
    · have h1 : Nat.card ↥K.1 = 8 := by
        rw [ht, Nat.card_congr Subgroup.topEquiv.toEquiv, d8_natCard]; norm_num
      omega
    · have hlt : 4 < Nat.card ↥L := by
        let S : Subgroup L := K.1.subgroupOf L
        have hScard : Nat.card ↥S = 4 := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL.le).toEquiv, h4]
        have hSne : S ≠ ⊤ := fun ht =>
          hKL.not_ge fun x hx => (ht.symm ▸ trivial : (⟨x, hx⟩ : L) ∈ S)
        have hind : 1 < S.index := by
          have := Subgroup.index_pos (H := S)
          have h1 : S.index ≠ 1 := fun h => hSne (Subgroup.index_eq_one.mp h)
          omega
        have hmul := S.index_mul_card
        rw [hScard] at hmul
        nlinarith
      have hdvd : Nat.card ↥L ∣ 8 := by
        have h := Subgroup.card_subgroup_dvd_card L
        rwa [d8_natCard] at h
      have h8 : Nat.card ↥L = 8 := by
        have hle := Nat.le_of_dvd (by decide : 0 < 8) hdvd
        interval_cases h : Nat.card ↥L <;> simp_all
      have hidx : L.index = 1 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8)
        (by have := L.index_mul_card; rw [h8, d8_natCard] at this; linarith)
      exact Subgroup.index_eq_one.mp hidx
  · rw [htop]; exact le_top

private def d8SubRot : Subgroup (DihedralGroup 4) where
  carrier := {g | match g with | .r _ => True | .sr _ => False}
  one_mem' := trivial
  mul_mem' {a b} ha hb := by
    cases a with
    | r i => cases b with | r j => trivial | sr _ => exact hb.elim
    | sr _ => exact ha.elim
  inv_mem' {a} ha := by
    cases a with | r _ => trivial | sr _ => exact ha.elim

private theorem natCard_d8SubRot : Nat.card ↥d8SubRot = 4 := by
  let e : ZMod 4 ≃ ↥d8SubRot :=
    { toFun := fun i => ⟨.r i, trivial⟩
      invFun := fun g => match g.1 with | .r i => i | .sr _ => 0
      left_inv := fun _ => rfl
      right_inv := fun ⟨g, hg⟩ => by cases g with | r _ => rfl | sr _ => exact hg.elim }
  rw [← Nat.card_congr e, Nat.card_zmod]

private def d8SubV4 : Subgroup (DihedralGroup 4) where
  carrier := {g | match g with | .r i => d8Parity i = 0 | .sr i => d8Parity i = 0}
  one_mem' := map_zero d8Parity
  mul_mem' {a b} ha hb := by
    cases a with
    | r i => cases b with
      | r j =>
        change d8Parity (i + j) = 0
        rw [map_add, ha, hb, add_zero]
      | sr j =>
        change d8Parity (j - i) = 0
        rw [map_sub, hb, ha, sub_zero]
    | sr i => cases b with
      | r j =>
        change d8Parity (i + j) = 0
        rw [map_add, ha, hb, add_zero]
      | sr j =>
        change d8Parity (j - i) = 0
        rw [map_sub, hb, ha, sub_zero]
  inv_mem' {a} ha := by
    cases a with
    | r i =>
      change d8Parity (-i) = 0
      rw [map_neg, ha, neg_zero]
    | sr i => exact ha

private theorem natCard_d8SubV4 : Nat.card ↥d8SubV4 = 4 := by
  have h0 : d8Parity 0 = 0 := by decide
  have h2 : d8Parity 2 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  let e : ZMod 2 × ZMod 2 ≃ ↥d8SubV4 :=
    { toFun := fun p =>
        if p.1 = 0 then
          if p.2 = 0 then ⟨.r 0, h0⟩ else ⟨.r 2, h2⟩
        else
          if p.2 = 0 then ⟨.sr 0, h0⟩ else ⟨.sr 2, h2⟩
      invFun := fun g =>
        match g.1 with
        | .r i => (0, if i = 0 then 0 else 1)
        | .sr i => (1, if i = 0 then 0 else 1)
      left_inv := fun ⟨a, b⟩ => by
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
          simp only [↓reduceIte, h10, h20]
      right_inv := fun ⟨g, hg⟩ => by
        cases g with
        | r i =>
          rcases zmod4_parity_eq_zero hg with rfl | rfl <;> simp [h10, h20]
        | sr i =>
          rcases zmod4_parity_eq_zero hg with rfl | rfl <;> simp [h10, h20] }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

private theorem d8_index_two_sign_hom {M : Subgroup (DihedralGroup 4)} (hM : Nat.card ↥M = 4) :
    ∃ η : (⊤ : Subgroup (DihedralGroup 4)) →* ℂˣ,
      (∀ m : M, (η ⟨m.1, trivial⟩ : ℂ) = 1) ∧
      ∃ g : (⊤ : Subgroup (DihedralGroup 4)), (η g : ℂ) = -1 := by
  classical
  have hidx : M.index = 2 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4)
    (by have := M.index_mul_card; rw [hM, d8_natCard] at this; linarith)
  have hnorm : M.Normal := Subgroup.normal_of_index_eq_two hidx
  have hqcard : Nat.card (DihedralGroup 4 ⧸ M) = 2 := by rw [← Subgroup.index_eq_card, hidx]
  have hq_sq : ∀ q : DihedralGroup 4 ⧸ M, q * q = 1 := fun q => by
    rw [← sq, ← hqcard, pow_card_eq_one']
  have hq_ne1 : ∀ q₁ q₂ : DihedralGroup 4 ⧸ M, q₁ ≠ 1 → q₂ ≠ 1 → q₁ = q₂ := by
    intro q₁ q₂ h1 h2
    let _ := Fintype.ofFinite (DihedralGroup 4 ⧸ M)
    have hfc : Fintype.card (DihedralGroup 4 ⧸ M) = 2 := by rwa [← Nat.card_eq_fintype_card]
    have hsub : ({1, q₁, q₂} : Finset (DihedralGroup 4 ⧸ M)).card ≤ 2 :=
      hfc ▸ Finset.card_le_univ _
    by_contra hne
    have h3 : ({1, q₁, q₂} : Finset (DihedralGroup 4 ⧸ M)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [h1.symm, h2.symm]
    omega
  let η : (⊤ : Subgroup (DihedralGroup 4)) →* ℂˣ :=
    { toFun := fun g => if g.1 ∈ M then 1 else -1
      map_one' := by simp [M.one_mem]
      map_mul' := fun a b => by
        by_cases ha : a.1 ∈ M <;> by_cases hb : b.1 ∈ M
        · simp [ha, hb, M.mul_mem ha hb]
        · have hab : a.1 * b.1 ∉ M := fun h => hb (by
            simpa using M.mul_mem (M.inv_mem ha) h)
          simp [ha, hb, hab]
        · have hab : a.1 * b.1 ∉ M := fun h => ha (by
            simpa using M.mul_mem h (M.inv_mem hb))
          simp [ha, hb, hab]
        · have hqa : (a.1 : DihedralGroup 4 ⧸ M) ≠ 1 := fun h =>
            ha (by rwa [QuotientGroup.eq_one_iff] at h)
          have hqb : (b.1 : DihedralGroup 4 ⧸ M) ≠ 1 := fun h =>
            hb (by rwa [QuotientGroup.eq_one_iff] at h)
          have hab : a.1 * b.1 ∈ M := by
            rw [← QuotientGroup.eq_one_iff]
            change (a.1 : DihedralGroup 4 ⧸ M) * (b.1 : DihedralGroup 4 ⧸ M) = 1
            rw [hq_ne1 _ _ hqa hqb, hq_sq]
          simp [ha, hb, hab] }
  have hne_top : M ≠ ⊤ := fun ht => by
    rw [ht, Subgroup.index_top] at hidx; omega
  have hex : ∃ g : DihedralGroup 4, g ∉ M := by
    by_contra hall; push Not at hall
    exact hne_top (eq_top_iff.mpr fun g _ => hall g)
  obtain ⟨g, hg⟩ := hex
  refine ⟨η, fun m => by simp [η, m.2], ⟨g, trivial⟩, by simp [η, hg]⟩

private theorem d8_exists_nonlin_irred :
    ∃ χ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup (DihedralGroup 4)),
      χ.1 1 = 2 ∧
      centralConstituent (le_top : frattini (DihedralGroup 4) ≤ ⊤) d8_frattini_comm χ ≠
        trivialIrredChar (frattini (DihedralGroup 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hNcomm : IsMulCommutative ↥(frattini (DihedralGroup 4)) :=
    ⟨⟨fun a b => Subtype.ext (d8_frattini_comm a.1 a.2 b.1 trivial).eq⟩⟩
  have hIrrN : Nat.card (TauCeti.irreducibleCharacters ℂ (frattini (DihedralGroup 4))) = 2 := by
    rw [card_irreducibleCharacters_of_isMulCommutative, natCard_frattini_dihedralGroup_four]
  have hnt : Nontrivial (TauCeti.irreducibleCharacters ℂ (frattini (DihedralGroup 4))) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨θ, hθ⟩ := exists_ne (trivialIrredChar (frattini (DihedralGroup 4)))
  obtain ⟨χ, -, hres⟩ := exists_irredChar_ind_and_res_of_nonabelian_prime_cube d8_natCard
    IsPGroup.not_isMulCommutative_dihedralGroup_four θ hθ
  refine ⟨χ, ?_, ?_⟩
  · have h1 := congrArg (fun f : TauCeti.ClassFunction ℂ (frattini (DihedralGroup 4)) => f.1 1) hres
    rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      irredCharToClassFun_apply, irredChar_one_eq_one_of_isMulCommutative θ, mul_one] at h1
    exact h1
  · have hcc : θ = centralConstituent (le_top : frattini (DihedralGroup 4) ≤ ⊤)
        d8_frattini_comm χ :=
      (centralConstituent_eq_iff le_top d8_frattini_comm χ θ).mpr
        ((charInnerProd_restrict_eq_iff_of_eq_smul le_top (by norm_num) hres θ).mpr rfl)
    exact hcc ▸ hθ

private theorem d8_principal_irred_is_linear
    (χ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup (DihedralGroup 4)))
    (hprinc : centralConstituent (le_top : frattini (DihedralGroup 4) ≤ ⊤) d8_frattini_comm χ =
      trivialIrredChar (frattini (DihedralGroup 4))) :
    ∃ φ : (⊤ : Subgroup (DihedralGroup 4)) →* ℂˣ, ∀ g, χ.1 g = (φ g : ℂ) := by
  classical
  obtain ⟨χnl, hχnl1, hχnl_ne⟩ := d8_exists_nonlin_irred
  let enum : Fin 5 → TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup (DihedralGroup 4))
    | 0 => d8LinIrred false false
    | 1 => d8LinIrred true false
    | 2 => d8LinIrred false true
    | 3 => d8LinIrred true true
    | 4 => χnl
  have hval_r1 : ∀ br bs : Bool,
      (d8LinIrred br bs).1 ⟨DihedralGroup.r 1, trivial⟩ = (boolSign br : ℂ) := fun br bs => by
    rw [d8LinIrred_apply]
    change (d8RotSign br 1 : ℂ) = (boolSign br : ℂ)
    have hp1 : d8Parity 1 ≠ 0 := by decide
    simp [d8RotSign, hp1]
  have hval_sr0 : ∀ br bs : Bool,
      (d8LinIrred br bs).1 ⟨DihedralGroup.sr 0, trivial⟩ = (boolSign bs : ℂ) := fun br bs => by
    rw [d8LinIrred_apply]
    change ((boolSign bs * d8RotSign br 0 : ℂˣ) : ℂ) = (boolSign bs : ℂ)
    simp [d8RotSign, d8Parity]
  have hval_one : ∀ br bs : Bool, (d8LinIrred br bs).1 1 = 1 := fun br bs => by
    rw [d8LinIrred_apply, OneMemClass.coe_one, map_one, Units.val_one]
  have hinj : Function.Injective enum := by
    intro i j hij
    have hlin_inj : ∀ b₁ b₂ c₁ c₂ : Bool,
        d8LinIrred b₁ b₂ = d8LinIrred c₁ c₂ → b₁ = c₁ ∧ b₂ = c₂ := fun b₁ b₂ c₁ c₂ h => by
      have hr := congrFun (congrArg Subtype.val h) ⟨DihedralGroup.r 1, trivial⟩
      have hs := congrFun (congrArg Subtype.val h) ⟨DihedralGroup.sr 0, trivial⟩
      rw [hval_r1, hval_r1] at hr
      rw [hval_sr0, hval_sr0] at hs
      constructor
      · cases b₁ <;> cases c₁ <;> simp [boolSign] at hr ⊢ <;> norm_num at hr
      · cases b₂ <;> cases c₂ <;> simp [boolSign] at hs ⊢ <;> norm_num at hs
    have hne_nl : ∀ b₁ b₂ : Bool, d8LinIrred b₁ b₂ ≠ χnl := fun b₁ b₂ h => by
      have h1 := congrFun (congrArg Subtype.val h) 1
      rw [hval_one, hχnl1] at h1
      norm_num at h1
    fin_cases i <;> fin_cases j <;> dsimp only [enum] at hij
    all_goals first
      | rfl
      | (have := hlin_inj _ _ _ _ hij; simp at this)
      | exact (hne_nl _ _ hij).elim
      | exact (hne_nl _ _ hij.symm).elim
  have hcard : Nat.card (TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup (DihedralGroup 4))) = 5 := by
    let eIrr : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup (DihedralGroup 4)) ≃
        TauCeti.irreducibleCharacters ℂ (DihedralGroup 4) :=
      { toFun := transportIrredChar Subgroup.topEquiv
        invFun := transportIrredChar Subgroup.topEquiv.symm
        left_inv := fun φ => Subtype.ext (by ext g; simp; rfl)
        right_inv := fun ψ => Subtype.ext (by ext g; simp) }
    let _ : Invertible (Nat.card (DihedralGroup 4) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [Nat.card_congr eIrr, TauCeti.card_irreducibleCharacters ℂ,
      TauCeti.card_conjClasses_dihedralGroup_four]
  let _ := Fintype.ofFinite (TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup (DihedralGroup 4)))
  have hsurj : Function.Surjective enum :=
    ((Fintype.bijective_iff_injective_and_card enum).mpr
      ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩).surjective
  obtain ⟨i, hi⟩ := hsurj χ
  fin_cases i
  · exact ⟨(d8LinHom false false).comp Subgroup.topEquiv.toMonoidHom, fun g => by
      rw [← hi, d8LinIrred_apply]; rfl⟩
  · exact ⟨(d8LinHom true false).comp Subgroup.topEquiv.toMonoidHom, fun g => by
      rw [← hi, d8LinIrred_apply]; rfl⟩
  · exact ⟨(d8LinHom false true).comp Subgroup.topEquiv.toMonoidHom, fun g => by
      rw [← hi, d8LinIrred_apply]; rfl⟩
  · exact ⟨(d8LinHom true true).comp Subgroup.topEquiv.toMonoidHom, fun g => by
      rw [← hi, d8LinIrred_apply]; rfl⟩
  · have hχeq : χnl = χ := hi
    exact (hχnl_ne (hχeq ▸ hprinc)).elim

/-- Counterexample on `DihedralGroup 4` (`p = 2`) showing that `Γ_{2,1}(D_8)` is not poset
homotopy-equivalent to `Γ_2(Φ(D_8))`. -/
theorem errata_frattini_proof_not_homotopyEquiv :
    IsEmpty (PosetHomotopyEquiv (Gamma_pe (DihedralGroup 4) 2 1)
      (Gamma_p (frattini (DihedralGroup 4)) 2)) := by
  refine ⟨fun e => ?_⟩
  let D8 := DihedralGroup 4
  let N : Subgroup D8 := frattini D8
  let isPrinc (x : Gamma_pe D8 2 1) : Prop :=
    centralConstituent (d8_frattini_le_sPe x.subgroup)
      (fun z hz g _ => d8_frattini_comm z hz g trivial) x.char = trivialIrredChar N
  let A : Set (Gamma_pe D8 2 1) := {x | Nat.card ↥x.subgroup.1 = 4 ∧ isPrinc x}
  let B : Set (Gamma_pe D8 2 1) := {x | x.subgroup.1 = ⊤ ∧ isPrinc x}
  have hAB_iff : ∀ x, x ∈ A ∪ B ↔ isPrinc x := fun x => by
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases d8_sPe_card_four_or_top x.subgroup with h4 | htop
      · exact Or.inl ⟨h4, h⟩
      · exact Or.inr ⟨htop, h⟩
  have hclosed : ∀ x ∈ A ∪ B, ∀ y : Gamma_pe D8 2 1, (x ≤ y ∨ y ≤ x) → y ∈ A ∪ B := by
    intro x hx y hxy
    rw [hAB_iff] at hx ⊢
    rcases hxy with ⟨hle, hne⟩ | ⟨hle, hne⟩
    · have hcc := centralConstituent_restrict_eq (d8_frattini_le_sPe x.subgroup) hle
        (fun z hz g _ => d8_frattini_comm z hz g trivial) hne
      exact hcc.symm.trans hx
    · have hcc := centralConstituent_restrict_eq (d8_frattini_le_sPe y.subgroup) hle
        (fun z hz g _ => d8_frattini_comm z hz g trivial) hne
      exact hcc.trans hx
  have hmin : ∀ a ∈ A, ∀ y : Gamma_pe D8 2 1, y ≤ a → y = a := by
    intro a ha y hya
    rcases d8_sPe_card_four_or_top y.subgroup with h4 | htop
    · have hle : y.subgroup.1 ≤ a.subgroup.1 := hya.1
      have heq_sub : y.subgroup.1 = a.subgroup.1 := by
        have hmul : Nat.card ↥(y.subgroup.1.subgroupOf a.subgroup.1) *
            (y.subgroup.1.subgroupOf a.subgroup.1).index = Nat.card ↥a.subgroup.1 :=
          Subgroup.card_mul_index _
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, h4, ha.1] at hmul
        have htopS : y.subgroup.1.subgroupOf a.subgroup.1 = ⊤ :=
          Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
            (hmul.trans (mul_one 4).symm))
        exact le_antisymm hle fun g hg =>
          (htopS.symm ▸ trivial : (⟨g, hg⟩ : a.subgroup.1) ∈ y.subgroup.1.subgroupOf a.subgroup.1)
      exact gamma_eq_of_le_of_subgroup_eq hya (Subtype.ext heq_sub)
    · exfalso
      have htop_le : (⊤ : Subgroup D8) ≤ a.subgroup.1 := htop ▸ hya.1
      have h8 : Nat.card ↥a.subgroup.1 = 8 := by
        rw [eq_top_iff.mpr htop_le, Nat.card_congr Subgroup.topEquiv.toEquiv, d8_natCard]
        norm_num
      have ha4 : Nat.card ↥a.subgroup.1 = 4 := ha.1
      omega
  have hmax : ∀ b ∈ B, ∀ y : Gamma_pe D8 2 1, b ≤ y → y = b := by
    intro b hb y hby
    have hytop : y.subgroup.1 = ⊤ := eq_top_iff.mpr (hb.1 ▸ hby.1)
    exact (gamma_eq_of_le_of_subgroup_eq hby (Subtype.ext (hb.1.trans hytop.symm))).symm
  let M₁ : S_pe D8 2 1 := ⟨d8SubRot,
    IsPGroup.isPGroup_two_dihedralGroup_four.to_subgroup _, by
    rw [natCard_d8SubRot]; decide⟩
  let M₂ : S_pe D8 2 1 := ⟨d8SubV4,
    IsPGroup.isPGroup_two_dihedralGroup_four.to_subgroup _, by
    rw [natCard_d8SubV4]; decide⟩
  have hM12 : M₁ ≠ M₂ := fun heq => by
    have hmem : DihedralGroup.r 1 ∈ M₁.1 := trivial
    rw [heq] at hmem
    exact (by decide : d8Parity 1 ≠ 0) hmem
  have hbelow : ∀ b ∈ B, ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ a₁ ≤ b ∧ a₂ ≤ b := by
    intro b hb
    have h1 : M₁.1 ≤ b.subgroup.1 := hb.1.symm ▸ le_top
    have h2 : M₂.1 ≤ b.subgroup.1 := hb.1.symm ▸ le_top
    obtain ⟨φ₁, hφ₁⟩ := exists_irredChar_le h1 b.char
    obtain ⟨φ₂, hφ₂⟩ := exists_irredChar_le h2 b.char
    refine ⟨⟨M₁, φ₁⟩, ⟨natCard_d8SubRot,
        (hAB_iff _).mp (hclosed b (Or.inr hb) ⟨M₁, φ₁⟩ (Or.inr ⟨h1, hφ₁⟩))⟩,
      ⟨M₂, φ₂⟩, ⟨natCard_d8SubV4,
        (hAB_iff _).mp (hclosed b (Or.inr hb) ⟨M₂, φ₂⟩ (Or.inr ⟨h2, hφ₂⟩))⟩,
      fun h => hM12 (congrArg Gamma_pe.subgroup h), ⟨h1, hφ₁⟩, ⟨h2, hφ₂⟩⟩
  have habove : ∀ a ∈ A, ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ a ≤ b₁ ∧ a ≤ b₂ := by
    intro a ha
    obtain ⟨χ₁, hχ₁⟩ := exists_le_irredChar (le_top : a.subgroup.1 ≤ ⊤) a.char
    have hb₁_mem : (⟨d8TopElem, χ₁⟩ : Gamma_pe D8 2 1) ∈ B :=
      ⟨rfl, (hAB_iff _).mp (hclosed a (Or.inl ha) ⟨d8TopElem, χ₁⟩ (Or.inl ⟨le_top, hχ₁⟩))⟩
    obtain ⟨φ₁, hφ₁⟩ := d8_principal_irred_is_linear χ₁ hb₁_mem.2
    obtain ⟨η, hηM, g₀, hg₀⟩ := d8_index_two_sign_hom ha.1
    let φ₂ : (⊤ : Subgroup D8) →* ℂˣ := η * φ₁
    let χ₂ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup D8) :=
      ⟨(Representation.ofLinearCharacter φ₂).character,
        TauCeti.character_mem_irreducibleCharacters (Representation.ofLinearCharacter φ₂)⟩
    have hres_eq : restrictIrredChar (le_top : a.subgroup.1 ≤ ⊤) χ₂ =
        restrictIrredChar (le_top : a.subgroup.1 ≤ ⊤) χ₁ := by
      ext m
      rw [restrictIrredChar_apply, restrictIrredChar_apply]
      change (Representation.ofLinearCharacter φ₂).character ⟨m.1, trivial⟩ = χ₁.1 ⟨m.1, trivial⟩
      rw [Representation.char_ofLinearCharacter, MonoidHom.mul_apply, Units.val_mul,
        hηM m, one_mul, hφ₁]
    have ha_le₂ : a ≤ ⟨d8TopElem, χ₂⟩ := ⟨le_top, hres_eq ▸ hχ₁⟩
    have hb₂_mem : (⟨d8TopElem, χ₂⟩ : Gamma_pe D8 2 1) ∈ B :=
      ⟨rfl, (hAB_iff _).mp (hclosed a (Or.inl ha) ⟨d8TopElem, χ₂⟩ (Or.inl ha_le₂))⟩
    have hne : (⟨d8TopElem, χ₁⟩ : Gamma_pe D8 2 1) ≠ ⟨d8TopElem, χ₂⟩ := fun heq => by
      have hχeq : χ₁ = χ₂ := by injection heq
      have hval := congrFun (congrArg Subtype.val hχeq) g₀
      have h2 : χ₂.1 g₀ = -(φ₁ g₀ : ℂ) := by
        change (Representation.ofLinearCharacter φ₂).character g₀ = _
        rw [Representation.char_ofLinearCharacter, MonoidHom.mul_apply, Units.val_mul,
          hg₀, neg_one_mul]
      rw [hφ₁ g₀, h2] at hval
      have h0 : (φ₁ g₀ : ℂ) = 0 := by
        have : (2 : ℂ) * (φ₁ g₀ : ℂ) = 0 := by linear_combination hval
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact (φ₁ g₀).ne_zero h0
    exact ⟨⟨d8TopElem, χ₁⟩, hb₁_mem, ⟨d8TopElem, χ₂⟩, hb₂_mem, hne, ⟨le_top, hχ₁⟩, ha_le₂⟩
  have hfix := posetHomotopic_id_fixes_on_bipartite hclosed hmin hmax hbelow habove
    e.left_inv_homotopic
  let injMap : Bool × Bool → Gamma_p N 2 := fun p => e.toFun ⟨d8TopElem, d8LinIrred p.1 p.2⟩
  have hinjMap : Function.Injective injMap := by
    intro p q hpq
    have hpB : (⟨d8TopElem, d8LinIrred p.1 p.2⟩ : Gamma_pe D8 2 1) ∈ A ∪ B := by
      refine Or.inr ⟨rfl, ?_⟩
      exact ((centralConstituent_eq_iff le_top d8_frattini_comm _ _).mpr
        ((charInnerProd_restrict_eq_iff_of_eq_smul le_top one_ne_zero
          (by simpa using d8_restrict_linIrred_frattini p.1 p.2) _).mpr rfl)).symm
    have hqB : (⟨d8TopElem, d8LinIrred q.1 q.2⟩ : Gamma_pe D8 2 1) ∈ A ∪ B := by
      refine Or.inr ⟨rfl, ?_⟩
      exact ((centralConstituent_eq_iff le_top d8_frattini_comm _ _).mpr
        ((charInnerProd_restrict_eq_iff_of_eq_smul le_top one_ne_zero
          (by simpa using d8_restrict_linIrred_frattini q.1 q.2) _).mpr rfl)).symm
    have heq : (⟨d8TopElem, d8LinIrred p.1 p.2⟩ : Gamma_pe D8 2 1) =
        ⟨d8TopElem, d8LinIrred q.1 q.2⟩ := by
      calc (⟨d8TopElem, d8LinIrred p.1 p.2⟩ : Gamma_pe D8 2 1)
          = e.invFun (e.toFun ⟨d8TopElem, d8LinIrred p.1 p.2⟩) := (hfix _ hpB).symm
        _ = e.invFun (e.toFun ⟨d8TopElem, d8LinIrred q.1 q.2⟩) := congrArg e.invFun hpq
        _ = ⟨d8TopElem, d8LinIrred q.1 q.2⟩ := hfix _ hqB
    have hχeq : d8LinIrred p.1 p.2 = d8LinIrred q.1 q.2 := by injection heq
    have hr := congrFun (congrArg Subtype.val hχeq) ⟨DihedralGroup.r 1, trivial⟩
    have hs := congrFun (congrArg Subtype.val hχeq) ⟨DihedralGroup.sr 0, trivial⟩
    have hp1 : d8Parity 1 ≠ 0 := by decide
    simp only [d8LinIrred_apply] at hr hs
    change (d8RotSign p.1 1 : ℂ) = (d8RotSign q.1 1 : ℂ) at hr
    change ((boolSign p.2 * d8RotSign p.1 0 : ℂˣ) : ℂ) =
      ((boolSign q.2 * d8RotSign q.1 0 : ℂˣ) : ℂ) at hs
    simp only [d8RotSign, hp1, ↓reduceIte, map_zero, mul_one] at hr hs
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    apply Prod.ext
    · cases p1 <;> cases q1 <;> simp [boolSign] at hr ⊢ <;> norm_num at hr
    · cases p2 <;> cases q2 <;> simp [boolSign] at hs ⊢ <;> norm_num at hs
  have hcardY : Nat.card (Gamma_p N 2) = 2 := by
    have hNcard : Nat.card N = 2 := natCard_frattini_dihedralGroup_four
    have : IsMulCommutative N :=
      ⟨⟨fun a b => Subtype.ext (d8_frattini_comm a.1 a.2 b.1 trivial).eq⟩⟩
    have htopN_all : ∀ u : S_p N 2, u.1 = ⊤ := fun u => by
      have hdvd : Nat.card ↥u.1 ∣ 2 := by
        have h := Subgroup.card_subgroup_dvd_card u.1
        rwa [hNcard] at h
      have hgt : 1 < Nat.card ↥u.1 := by simpa using u.2.2
      have h2 : Nat.card ↥u.1 = 2 := by
        have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
        omega
      exact Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
        (by have := u.1.index_mul_card; rw [h2, hNcard] at this; linarith))
    let topN : S_p N 2 := ⟨⊤, IsPGroup.iff_card.mpr
      ⟨1, by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hNcard, pow_one]⟩, by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hNcard, pow_zero]; decide⟩
    let eqv : Gamma_p N 2 ≃ TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup N) :=
      { toFun := fun x => transportIrredChar (MulEquiv.subgroupCongr (htopN_all x.subgroup)) x.char
        invFun := fun φ => ⟨topN, φ⟩
        left_inv := fun x =>
          Gamma_pe.ext (Subtype.ext (htopN_all x.subgroup).symm) fun a b hab => by
            rw [transportIrredChar_apply]; exact congrArg x.char.1 (Subtype.ext hab)
        right_inv := fun φ => Subtype.ext (by ext a; rw [transportIrredChar_apply]; rfl) }
    rw [Nat.card_congr eqv, card_irreducibleCharacters_of_isMulCommutative (⊤ : Subgroup N),
      Nat.card_congr Subgroup.topEquiv.toEquiv, hNcard]
  have hle4 : Nat.card (Bool × Bool) ≤ Nat.card (Gamma_p N 2) :=
    Nat.card_le_card_of_injective injMap hinjMap
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, hcardY] at hle4
  omega

end FrattiniCounterexamples

/-! ### 2. Counterexample for Restriction of Direct-Product Irreducible Characters -/

section DirectProductCounterexample

/-- Counterexample on `C_2 × D_8` showing that the restriction of an internal direct-product
irreducible character `φ × ψ` to the first factor equals `ψ(1) • φ` rather than `φ` when `ψ` is
non-linear. -/
theorem errata_direct_product_restriction_not_eq :
    ∃ (A B : Subgroup (Multiplicative (ZMod 2) × DihedralGroup 4))
      (hdisj : A ⊓ B = ⊥) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b),
      A.Normal ∧ B.Normal ∧ A ⊔ B = ⊤ ∧
      ∃ (φ : TauCeti.irreducibleCharacters ℂ A) (ψ : TauCeti.irreducibleCharacters ℂ B),
        ψ.1 1 = 2 ∧
        restrictIrredChar le_sup_left (internalProdIrredChar hdisj hcomm φ ψ) =
          (2 : ℂ) • irredCharToClassFun φ ∧
        restrictIrredChar le_sup_left (internalProdIrredChar hdisj hcomm φ ψ) ≠
          irredCharToClassFun φ := by
  let G := Multiplicative (ZMod 2) × DihedralGroup 4
  let A : Subgroup G := (MonoidHom.inl (Multiplicative (ZMod 2)) (DihedralGroup 4)).range
  let B : Subgroup G := (MonoidHom.inr (Multiplicative (ZMod 2)) (DihedralGroup 4)).range
  have hdisj : A ⊓ B = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro ⟨a, b⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact Prod.ext (congrArg Prod.fst hy).symm (congrArg Prod.snd hx).symm
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change (x * 1, 1 * y) = (1 * x, y * 1)
    simp
  have hAnorm : A.Normal := ⟨by
    rintro _ ⟨x, rfl⟩ ⟨g₁, g₂⟩
    exact ⟨g₁ * x * g₁⁻¹, Prod.ext rfl (by change 1 = g₂ * 1 * g₂⁻¹; group)⟩⟩
  have hBnorm : B.Normal := ⟨by
    rintro _ ⟨y, rfl⟩ ⟨g₁, g₂⟩
    exact ⟨g₂ * y * g₂⁻¹, Prod.ext (by change 1 = g₁ * 1 * g₁⁻¹; group) rfl⟩⟩
  have hsup : A ⊔ B = ⊤ := eq_top_iff.mpr fun ⟨a, b⟩ _ => by
    have hmul : (a, b) = (a, 1) * (1, b) := by ext <;> simp
    rw [hmul]
    exact Subgroup.mul_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
  obtain ⟨χnl, hχnl1, -⟩ := d8_exists_nonlin_irred
  let eB : (⊤ : Subgroup (DihedralGroup 4)) ≃* B :=
    { toFun := fun x => ⟨(1, x.1), ⟨x.1, rfl⟩⟩
      invFun := fun y => ⟨y.1.2, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun y => by
        rcases y with ⟨⟨a, b⟩, ⟨c, hc⟩⟩
        apply Subtype.ext
        exact Prod.ext (by simpa using congrArg Prod.fst hc) rfl
      map_mul' := fun _ _ => Subtype.ext (Prod.ext (one_mul 1).symm rfl) }
  let φ : TauCeti.irreducibleCharacters ℂ A := trivialIrredChar A
  let ψ : TauCeti.irreducibleCharacters ℂ B := transportIrredChar eB χnl
  have hψ1 : ψ.1 1 = 2 := by
    dsimp only [ψ]
    rw [transportIrredChar_apply, map_one, hχnl1]
  have hres : restrictIrredChar le_sup_left (internalProdIrredChar hdisj hcomm φ ψ) =
      (2 : ℂ) • irredCharToClassFun φ := by
    ext a
    rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      irredCharToClassFun_apply]
    have ha : (⟨a.1, (le_sup_left : A ≤ A ⊔ B) a.2⟩ : ↥(A ⊔ B)) =
        ⟨a.1 * (1 : B).1, Subgroup.mul_mem_sup a.2 (1 : B).2⟩ := Subtype.ext (mul_one a.1).symm
    rw [ha, internalProdIrredChar_apply_mul, hψ1, mul_comm]
  refine ⟨A, B, hdisj, hcomm, hAnorm, hBnorm, hsup, φ, ψ, hψ1, hres, fun h => ?_⟩
  have h1 := congrArg (fun f : TauCeti.ClassFunction ℂ A => f.1 1) (hres.symm.trans h)
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, irredCharToClassFun_apply,
    trivialIrredChar_apply] at h1
  norm_num at h1

end DirectProductCounterexample

/-! ### 3. Counterexample for Non-Abelian `K₂ ⊔ H₁` in the `I = 1` Branch -/

section TheoremCCounterexample

private def c4WreathAct :
    Multiplicative (ZMod 2) →*
      MulAut (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) where
  toFun c := if Multiplicative.toAdd c = 0 then 1 else MulEquiv.prodComm
  map_one' := by simp
  map_mul' a b := by
    have hmul : Multiplicative.toAdd (a * b) = Multiplicative.toAdd a + Multiplicative.toAdd b :=
      toAdd_mul a b
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [hmul]
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
      rw [ha, hb]
    · simp
    · simp [h10]
    · simp [h10]
    · simp only [h11, h10, ↓reduceIte]
      ext ⟨u, v⟩ <;> rfl

private theorem c4WreathAct_apply (c : Multiplicative (ZMod 2)) :
    c4WreathAct c = if Multiplicative.toAdd c = 0 then 1 else MulEquiv.prodComm := rfl

private abbrev C4Wreath :=
  SemidirectProduct (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))
    (Multiplicative (ZMod 2)) c4WreathAct

private def wA (x : C4Wreath) : ZMod 4 := Multiplicative.toAdd x.left.1
private def wB (x : C4Wreath) : ZMod 4 := Multiplicative.toAdd x.left.2
private def wC (x : C4Wreath) : ZMod 2 := Multiplicative.toAdd x.right

private def wMk (a b : ZMod 4) (c : ZMod 2) : C4Wreath :=
  ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd b), Multiplicative.ofAdd c⟩

private theorem wA_wMk (a b : ZMod 4) (c : ZMod 2) : wA (wMk a b c) = a := rfl
private theorem wB_wMk (a b : ZMod 4) (c : ZMod 2) : wB (wMk a b c) = b := rfl
private theorem wC_wMk (a b : ZMod 4) (c : ZMod 2) : wC (wMk a b c) = c := rfl

private theorem w_ext {x y : C4Wreath} (ha : wA x = wA y) (hb : wB x = wB y) (hc : wC x = wC y) :
    x = y := by
  rcases x with ⟨⟨x1, x2⟩, xc⟩
  rcases y with ⟨⟨y1, y2⟩, yc⟩
  have h1 : x1 = y1 := Multiplicative.toAdd.injective ha
  have h2 : x2 = y2 := Multiplicative.toAdd.injective hb
  have h3 : xc = yc := Multiplicative.toAdd.injective hc
  subst h1; subst h2; subst h3; rfl

private theorem wC_mul (x y : C4Wreath) : wC (x * y) = wC x + wC y := by
  dsimp only [wC]
  rw [SemidirectProduct.mul_right]
  exact toAdd_mul x.right y.right

private theorem wA_mul_of_zero {x y : C4Wreath} (hx : wC x = 0) :
    wA (x * y) = wA x + wA y := by
  have hx1 : x.right = 1 := Multiplicative.toAdd.injective hx
  dsimp only [wA]
  rw [SemidirectProduct.mul_left, hx1, map_one]
  rfl

private theorem wB_mul_of_zero {x y : C4Wreath} (hx : wC x = 0) :
    wB (x * y) = wB x + wB y := by
  have hx1 : x.right = 1 := Multiplicative.toAdd.injective hx
  dsimp only [wB]
  rw [SemidirectProduct.mul_left, hx1, map_one]
  rfl

private theorem c4WreathAct_fix_of_eq (c : Multiplicative (ZMod 2))
    {p : Multiplicative (ZMod 4) × Multiplicative (ZMod 4)}
    (hp : Multiplicative.toAdd p.1 = Multiplicative.toAdd p.2) :
    c4WreathAct c p = p := by
  rw [c4WreathAct_apply]
  split_ifs
  · rfl
  · exact Prod.ext (Multiplicative.toAdd.injective hp.symm) (Multiplicative.toAdd.injective hp)

private theorem wA_mul_of_eq {x y : C4Wreath} (hy : wA y = wB y) :
    wA (x * y) = wA x + wA y := by
  dsimp only [wA]
  rw [SemidirectProduct.mul_left, c4WreathAct_fix_of_eq x.right hy]
  rfl

private theorem wB_mul_of_eq {x y : C4Wreath} (hy : wA y = wB y) :
    wB (x * y) = wB x + wB y := by
  dsimp only [wB]
  rw [SemidirectProduct.mul_left, c4WreathAct_fix_of_eq x.right hy]
  rfl

/-- Counterexample on the wreath product `(C_4 × C_4) ⋊ C_2` of order `2 ^ 5` satisfying all
standing and local hypotheses of the `I = 1` branch of the proof for `Γ_{p,1}(G)` (including
`H ∩ K ≠ ⊥` for every subgroup `K` of order `4`), where `K₂` and `H₁ = K₁ ⊓ H` are abelian yet
`K₂ ⊔ H₁` is non-abelian and therefore cannot be their internal direct product. -/
theorem errata_theoremC_proof_K2H1_nonabelian :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsPGroup 2 G ∧
      Nat.card G = 2 ^ 5 ∧
      (⨅ (K : Subgroup G) (_ : Nat.card ↥K = 4), K) = ⊥ ∧
      ∃ (H K₁ K₂ Z : Subgroup G),
        H.Normal ∧
        Nat.card ↥H = 4 ∧ Nat.card ↥K₁ = 4 ∧ Nat.card ↥K₂ = 4 ∧
        K₁ ≠ H ∧ K₂ ≠ H ∧
        (∀ K : Subgroup G, Nat.card ↥K = 4 → H ⊓ K ≠ ⊥) ∧
        Z ≤ H ⊓ Subgroup.center G ∧ Nat.card ↥Z = 2 ∧
        (K₁ ⊓ H) ⊓ (K₂ ⊓ H) = ⊥ ∧
        (K₁ ⊓ H) ⊔ (K₂ ⊓ H) = H ∧
        Z ⊓ (K₁ ⊓ H) = ⊥ ∧
        IsMulCommutative ↥K₂ ∧ IsMulCommutative ↥(K₁ ⊓ H) ∧
        ¬ IsMulCommutative ↥(K₂ ⊔ (K₁ ⊓ H)) := by
  have hFin : Finite C4Wreath := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hGcard : Nat.card C4Wreath = 2 ^ 5 := by
    rw [SemidirectProduct.card, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]
    norm_num
  let H : Subgroup C4Wreath :=
    { carrier := {x | wC x = 0 ∧ 2 * wA x = 0 ∧ 2 * wB x = 0}
      one_mem' := ⟨rfl, by decide, by decide⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨by rw [wC_mul, hx.1, hy.1, add_zero],
         by rw [wA_mul_of_zero hx.1, mul_add, hx.2.1, hy.2.1, add_zero],
         by rw [wB_mul_of_zero hx.1, mul_add, hx.2.2, hy.2.2, add_zero]⟩
      inv_mem' := fun {x} hx => by
        have hx1 : x.right = 1 := Multiplicative.toAdd.injective hx.1
        have hc : wC x⁻¹ = 0 := by
          dsimp only [wC]; rw [SemidirectProduct.inv_right, hx1, inv_one]; rfl
        have ha : wA x⁻¹ = -wA x := by
          dsimp only [wA]; rw [SemidirectProduct.inv_left, hx1, inv_one, map_one]; rfl
        have hb : wB x⁻¹ = -wB x := by
          dsimp only [wB]; rw [SemidirectProduct.inv_left, hx1, inv_one, map_one]; rfl
        exact ⟨hc, by rw [ha, mul_neg, hx.2.1, neg_zero], by rw [hb, mul_neg, hx.2.2, neg_zero]⟩ }
  let K₁ : Subgroup C4Wreath :=
    { carrier := {x | wC x = 0 ∧ wB x = 0}
      one_mem' := ⟨rfl, rfl⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨by rw [wC_mul, hx.1, hy.1, add_zero],
         by rw [wB_mul_of_zero hx.1, hx.2, hy.2, add_zero]⟩
      inv_mem' := fun {x} hx => by
        have hx1 : x.right = 1 := Multiplicative.toAdd.injective hx.1
        have hc : wC x⁻¹ = 0 := by
          dsimp only [wC]; rw [SemidirectProduct.inv_right, hx1, inv_one]; rfl
        have hb : wB x⁻¹ = -wB x := by
          dsimp only [wB]; rw [SemidirectProduct.inv_left, hx1, inv_one, map_one]; rfl
        exact ⟨hc, by rw [hb, hx.2, neg_zero]⟩ }
  let K₂ : Subgroup C4Wreath :=
    { carrier := {x | wA x = wB x ∧ 2 * wA x = 0}
      one_mem' := ⟨rfl, by decide⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨by rw [wA_mul_of_eq hy.1, wB_mul_of_eq hy.1, hx.1, hy.1],
         by rw [wA_mul_of_eq hy.1, mul_add, hx.2, hy.2, add_zero]⟩
      inv_mem' := fun {x} hx => by
        have hinv_eq : Multiplicative.toAdd x.left⁻¹.1 = Multiplicative.toAdd x.left⁻¹.2 := by
          change -wA x = -wB x
          rw [hx.1]
        have hfix := c4WreathAct_fix_of_eq x.right⁻¹ hinv_eq
        have ha : wA x⁻¹ = -wA x := by
          dsimp only [wA]; rw [SemidirectProduct.inv_left, hfix]; rfl
        have hb : wB x⁻¹ = -wB x := by
          dsimp only [wB]; rw [SemidirectProduct.inv_left, hfix]; rfl
        exact ⟨by rw [ha, hb, hx.1], by rw [ha, mul_neg, hx.2, neg_zero]⟩ }
  let Z : Subgroup C4Wreath := K₂ ⊓ H
  have hHnorm : H.Normal := ⟨fun h hh g => by
    have hconj : g * h * g⁻¹ = SemidirectProduct.inl (c4WreathAct g.right h.left) := by
      have h1 : h = SemidirectProduct.inl h.left :=
        w_ext rfl rfl (by simpa [wC] using hh.1)
      have h2 : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
        (SemidirectProduct.inl_left_mul_inr_right g).symm
      calc g * h * g⁻¹
          = (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) *
              SemidirectProduct.inl h.left *
              (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right)⁻¹ := by
            conv_lhs => rw [h1, h2]
        _ = SemidirectProduct.inl g.left *
              (SemidirectProduct.inr g.right * SemidirectProduct.inl h.left *
                SemidirectProduct.inr g.right⁻¹) *
              SemidirectProduct.inl g.left⁻¹ := by simp only [mul_inv_rev, map_inv]; group
        _ = SemidirectProduct.inl g.left * SemidirectProduct.inl (c4WreathAct g.right h.left) *
              SemidirectProduct.inl g.left⁻¹ := by rw [← SemidirectProduct.inl_aut]
        _ = SemidirectProduct.inl (g.left * c4WreathAct g.right h.left * g.left⁻¹) := by
            simp only [map_mul]
        _ = SemidirectProduct.inl (c4WreathAct g.right h.left) := by
            congr 1; exact mul_inv_cancel_comm _ _
    rw [hconj]
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only [wA]
      rw [SemidirectProduct.left_inl, c4WreathAct_apply]
      split_ifs
      · exact hh.2.1
      · exact hh.2.2
    · dsimp only [wB]
      rw [SemidirectProduct.left_inl, c4WreathAct_apply]
      split_ifs
      · exact hh.2.2
      · exact hh.2.1⟩
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hHcard : Nat.card ↥H = 4 := by
    let e : ZMod 2 × ZMod 2 ≃ ↥H :=
      { toFun := fun p =>
          ⟨wMk (if p.1 = 0 then 0 else 2) (if p.2 = 0 then 0 else 2) 0,
            ⟨rfl, by rw [wA_wMk]; split_ifs <;> decide, by rw [wB_wMk]; split_ifs <;> decide⟩⟩
        invFun := fun x => (if wA x.1 = 0 then 0 else 1, if wB x.1 = 0 then 0 else 1)
        left_inv := fun ⟨a, b⟩ => by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
            simp [wA_wMk, wB_wMk, h20, h10]
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (w_ext
          (by rcases zmod4_two_mul_eq_zero hx.2.1 with h | h <;> simp [wA_wMk, h, h20, h10])
          (by rcases zmod4_two_mul_eq_zero hx.2.2 with h | h <;> simp [wB_wMk, h, h20, h10])
          hx.1.symm) }
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  have hK1card : Nat.card ↥K₁ = 4 := by
    let e : ZMod 4 ≃ ↥K₁ :=
      { toFun := fun a => ⟨wMk a 0 0, ⟨rfl, rfl⟩⟩
        invFun := fun x => wA x.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (w_ext rfl hx.2.symm hx.1.symm) }
    rw [← Nat.card_congr e, Nat.card_zmod]
  have hK2card : Nat.card ↥K₂ = 4 := by
    let e : ZMod 2 × ZMod 2 ≃ ↥K₂ :=
      { toFun := fun p =>
          ⟨wMk (if p.1 = 0 then 0 else 2) (if p.1 = 0 then 0 else 2) p.2,
            ⟨rfl, by rw [wA_wMk]; split_ifs <;> decide⟩⟩
        invFun := fun x => (if wA x.1 = 0 then 0 else 1, wC x.1)
        left_inv := fun ⟨a, b⟩ => by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            simp [wA_wMk, wC_wMk, h20, h10]
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (w_ext
          (by rcases zmod4_two_mul_eq_zero hx.2 with h | h <;> simp [wA_wMk, h, h20, h10])
          (by
            rw [← hx.1]
            rcases zmod4_two_mul_eq_zero hx.2 with h | h <;> simp [wB_wMk, h, h20, h10])
          rfl) }
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  have hZcard : Nat.card ↥Z = 2 := by
    let e : ZMod 2 ≃ ↥Z :=
      { toFun := fun a =>
          ⟨wMk (if a = 0 then 0 else 2) (if a = 0 then 0 else 2) 0,
            ⟨⟨rfl, by rw [wA_wMk]; split_ifs <;> decide⟩,
             ⟨rfl, by rw [wA_wMk]; split_ifs <;> decide, by rw [wB_wMk]; split_ifs <;> decide⟩⟩⟩
        invFun := fun x => if wA x.1 = 0 then 0 else 1
        left_inv := fun a => by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [wA_wMk, h20, h10]
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (w_ext
          (by rcases zmod4_two_mul_eq_zero hx.1.2 with h | h <;> simp [wA_wMk, h, h20, h10])
          (by
            rw [← hx.1.1]
            rcases zmod4_two_mul_eq_zero hx.1.2 with h | h <;> simp [wB_wMk, h, h20, h10])
          hx.2.1.symm) }
    rw [← Nat.card_congr e, Nat.card_zmod]
  have hK12_bot : K₁ ⊓ K₂ = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x ⟨hx1, hx2⟩
    exact w_ext (hx2.1.trans hx1.2) hx1.2 hx1.1
  have hI_bot : (⨅ (K : Subgroup C4Wreath) (_ : Nat.card ↥K = 4), K) = ⊥ :=
    le_bot_iff.mp (hK12_bot ▸ le_inf (iInf₂_le K₁ hK1card) (iInf₂_le K₂ hK2card))
  have hall_hit : ∀ K : Subgroup C4Wreath, Nat.card ↥K = 4 → H ⊓ K ≠ ⊥ := by
    intro K hKcard
    let f : K →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom.domRestrict K
    have hmul := Subgroup.card_mul_index f.ker
    have hidx_le : f.ker.index ≤ 2 := by
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
      calc Nat.card ↥f.range ≤ Nat.card (Multiplicative (ZMod 2)) :=
            (Subgroup.card_le_of_le (le_top : f.range ≤ ⊤)).trans_eq
              (Nat.card_congr Subgroup.topEquiv.toEquiv)
        _ = 2 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hKcard] at hmul
    have hker_gt : 1 < Nat.card ↥f.ker := by
      have hpos : 0 < f.ker.index := Subgroup.index_pos
      nlinarith
    have : Nontrivial ↥f.ker := Finite.one_lt_card_iff_nontrivial.mp hker_gt
    obtain ⟨⟨⟨x, hxK⟩, hxker⟩, hxne1⟩ := exists_ne (1 : ↥f.ker)
    have hx_ne : x ≠ 1 := fun h => hxne1 (Subtype.ext (Subtype.ext h))
    have hxc : wC x = 0 := by
      have h1 : x.right = 1 := hxker
      change Multiplicative.toAdd x.right = 0
      rw [h1]; rfl
    have hx2_memH : x * x ∈ H := by
      refine ⟨by rw [wC_mul, hxc, add_zero], ?_, ?_⟩
      · rw [wA_mul_of_zero hxc]
        generalize wA x = a; fin_cases a <;> decide
      · rw [wB_mul_of_zero hxc]
        generalize wB x = b; fin_cases b <;> decide
    by_cases hx2 : x * x = 1
    · have hxH : x ∈ H := ⟨hxc, by
        have h := congrArg wA hx2
        rw [wA_mul_of_zero hxc] at h
        have h' : wA x + wA x = 0 := h
        rwa [two_mul], by
        have h := congrArg wB hx2
        rw [wB_mul_of_zero hxc] at h
        have h' : wB x + wB x = 0 := h
        rwa [two_mul]⟩
      intro hbot
      exact hx_ne (Subgroup.mem_bot.mp (hbot ▸ (⟨hxH, hxK⟩ : x ∈ H ⊓ K)))
    · intro hbot
      exact hx2 (Subgroup.mem_bot.mp (hbot ▸ (⟨hx2_memH, K.mul_mem hxK hxK⟩ : x * x ∈ H ⊓ K)))
  have hZle : Z ≤ H ⊓ Subgroup.center C4Wreath := by
    refine le_inf inf_le_right fun z hz => Subgroup.mem_center_iff.mpr fun g => ?_
    exact w_ext
      (by rw [wA_mul_of_eq hz.1.1, wA_mul_of_zero hz.2.1, add_comm])
      (by rw [wB_mul_of_eq hz.1.1, wB_mul_of_zero hz.2.1, add_comm])
      (by rw [wC_mul, wC_mul, add_comm])
  have hH12_bot : (K₁ ⊓ H) ⊓ (K₂ ⊓ H) = ⊥ :=
    le_bot_iff.mp (hK12_bot ▸ inf_le_inf inf_le_left inf_le_left)
  have hH12_sup : (K₁ ⊓ H) ⊔ (K₂ ⊓ H) = H := by
    refine le_antisymm (sup_le inf_le_right inf_le_right) fun x hx => ?_
    let u := wMk (wA x - wB x) 0 0
    let v := wMk (wB x) (wB x) 0
    have hu : u ∈ K₁ ⊓ H := ⟨⟨rfl, rfl⟩,
      ⟨rfl, by rw [wA_wMk, mul_sub, hx.2.1, hx.2.2, sub_self], by rw [wB_wMk]; decide⟩⟩
    have hv : v ∈ K₂ ⊓ H := ⟨⟨rfl, by rw [wA_wMk]; exact hx.2.2⟩,
      ⟨rfl, by rw [wA_wMk]; exact hx.2.2, by rw [wB_wMk]; exact hx.2.2⟩⟩
    have hmul : u * v = x := w_ext
      (by rw [wA_mul_of_zero rfl, wA_wMk, wA_wMk]; ring)
      (by rw [wB_mul_of_zero rfl, wB_wMk, wB_wMk]; ring)
      (by rw [wC_mul, wC_wMk, wC_wMk, hx.1, add_zero])
    exact hmul ▸ Subgroup.mul_mem_sup hu hv
  have hK2comm : IsMulCommutative ↥K₂ := ⟨⟨fun x y => Subtype.ext (w_ext
    (by rw [Subgroup.coe_mul, Subgroup.coe_mul, wA_mul_of_eq y.2.1, wA_mul_of_eq x.2.1, add_comm])
    (by rw [Subgroup.coe_mul, Subgroup.coe_mul, wB_mul_of_eq y.2.1, wB_mul_of_eq x.2.1, add_comm])
    (by rw [Subgroup.coe_mul, Subgroup.coe_mul, wC_mul, wC_mul, add_comm]))⟩⟩
  have hH1comm : IsMulCommutative ↥(K₁ ⊓ H) := ⟨⟨fun x y => Subtype.ext (w_ext
    (by rw [Subgroup.coe_mul, Subgroup.coe_mul, wA_mul_of_zero x.2.1.1, wA_mul_of_zero y.2.1.1,
      add_comm])
    (by rw [Subgroup.coe_mul, Subgroup.coe_mul, wB_mul_of_zero x.2.1.1, wB_mul_of_zero y.2.1.1,
      add_comm])
    (by rw [Subgroup.coe_mul, Subgroup.coe_mul, wC_mul, wC_mul, add_comm]))⟩⟩
  have hnonab : ¬ IsMulCommutative ↥(K₂ ⊔ (K₁ ⊓ H)) := by
    intro hcomm
    let u : ↥(K₂ ⊔ (K₁ ⊓ H)) := ⟨wMk 0 0 1, Subgroup.mem_sup_left ⟨rfl, by decide⟩⟩
    let v : ↥(K₂ ⊔ (K₁ ⊓ H)) :=
      ⟨wMk 2 0 0, Subgroup.mem_sup_right ⟨⟨rfl, rfl⟩, ⟨rfl, by decide, by decide⟩⟩⟩
    have hmul := congrArg (fun z : ↥(K₂ ⊔ (K₁ ⊓ H)) => wA z.1) (hcomm.is_comm.comm u v)
    have h1 : wA (u.1 * v.1) = 0 := by
      dsimp only [u, v, wA, wMk]
      rw [SemidirectProduct.mul_left, c4WreathAct_apply]
      change Multiplicative.toAdd (Multiplicative.ofAdd (0 : ZMod 4) *
        ((if (1 : ZMod 2) = 0 then (1 : MulAut _) else MulEquiv.prodComm)
          (Multiplicative.ofAdd (2 : ZMod 4), Multiplicative.ofAdd (0 : ZMod 4))).1) = 0
      simp [show (1 : ZMod 2) ≠ 0 by decide]
    have h2 : wA (v.1 * u.1) = 2 := by
      rw [wA_mul_of_zero rfl, wA_wMk, wA_wMk]
      decide
    change wA (u.1 * v.1) = wA (v.1 * u.1) at hmul
    rw [h1, h2] at hmul
    exact (by decide : (0 : ZMod 4) ≠ 2) hmul
  refine ⟨C4Wreath, inferInstance, hFin, IsPGroup.iff_card.mpr ⟨5, hGcard⟩, hGcard, hI_bot,
    H, K₁, K₂, Z, hHnorm, hHcard, hK1card, hK2card,
    fun h => by
      have : wMk 1 0 0 ∈ H := h ▸ (⟨rfl, rfl⟩ : wMk 1 0 0 ∈ K₁)
      exact (by decide : 2 * (1 : ZMod 4) ≠ 0) this.2.1,
    fun h => by
      have : wMk 0 0 1 ∈ H := h ▸ (⟨rfl, by decide⟩ : wMk 0 0 1 ∈ K₂)
      exact (by decide : (1 : ZMod 2) ≠ 0) this.1,
    hall_hit, hZle, hZcard, hH12_bot, hH12_sup, by rwa [inf_comm] at hH12_bot,
    hK2comm, hH1comm, hnonab⟩

end TheoremCCounterexample

/-! ### 4. Concrete Non-Vacuity Witnesses for Theorems A and B -/

section NonVacuityWitnesses

/-- Non-vacuity witness for the elementary-abelian branch of the Sylow reduction theorem on
`C_2 ^ 3` with `p = 2` and `e = 1`. -/
theorem theoremA_witness_elemAbelian_two_three
    (P : Sylow 2 (Multiplicative (Fin 3 → ZMod 2))) :
    (∃ H : Subgroup P, Nonempty (H ≃* Multiplicative (Fin 3 → ZMod 2))) ∧
    PosetConnected (Gamma_pe (Multiplicative (Fin 3 → ZMod 2)) 2 1) ∧
    Nat.card (PosetPiZero (Gamma_pe (Multiplicative (Fin 3 → ZMod 2)) 2 1)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := Multiplicative (Fin 3 → ZMod 2)
  have hGcard : Nat.card G = 2 ^ 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hPcard : Nat.card ↥P.1 = 2 ^ 3 := by
    rw [P.card_eq_multiplicity, hGcard, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have hPtop : P.1 = ⊤ := Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8)
    (by have := P.1.index_mul_card; rw [hPcard, hGcard] at this; linarith))
  let ePG : P ≃* G := (MulEquiv.subgroupCongr hPtop).trans Subgroup.topEquiv
  let eH : (⊤ : Subgroup P) ≃* G := Subgroup.topEquiv.trans ePG
  have hsub : ∃ H : Subgroup P, Nonempty (H ≃* G) := ⟨⊤, ⟨eH⟩⟩
  have hA := theoremA_of_subgroup (e := 1) P (Or.inr hsub)
  have hcard1 : Nat.card (PosetPiZero (Gamma_pe G 2 1)) = 1 := by
    rw [card_piZero_gamma_pe_of_mulEquiv ePG.symm]
    exact (posetConnected_def _).mp hA.1
  exact ⟨hsub, (posetConnected_def _).mpr hcard1, hcard1⟩

private theorem perm_fin3_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

private theorem subgroup_eq_top_of_card_eq {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (h : Nat.card ↥H = Nat.card G) : H = ⊤ :=
  Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_right Nat.card_pos
    (by have := H.index_mul_card; rw [h] at this; exact this.trans (one_mul _).symm))

/-- Non-vacuity witness for the unique-order-`p`-subgroup branch of the `Γ_p(G)` disconnectedness
characterization on `S_3` with `p = 3`. -/
theorem theoremB_witness_symm_three_p3 (P : Sylow 3 (Equiv.Perm (Fin 3))) :
    (∃! H : Subgroup P, Nat.card ↥H = 3) ∧
    PosetDisconnected (Gamma_p (Equiv.Perm (Fin 3)) 3) ∧
    Nat.card (PosetPiZero (Gamma_p (Equiv.Perm (Fin 3)) 3)) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hPcard : Nat.card ↥P.1 = 3 := by
    rw [P.card_eq_multiplicity, perm_fin3_card]
    have hfac : (6 : ℕ).factorization 3 = 1 := by
      have : (6 : ℕ) = 2 * 3 := by norm_num
      rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_three]
      have h23 : (2 : ℕ).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      omega
    rw [hfac, pow_one]
  have huniq : ∃! H : Subgroup P, Nat.card ↥H = 3 :=
    ⟨⊤, by dsimp only; rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hPcard],
      fun H hH => subgroup_eq_top_of_card_eq (hH.trans hPcard.symm)⟩
  have hPidx : P.1.index = 2 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3)
    (by have := P.1.index_mul_card; rw [hPcard, perm_fin3_card] at this; linarith)
  have hPnorm : P.1.Normal := Subgroup.normal_of_index_eq_two hPidx
  have hohm : P.1.ohm 3 1 = P.1 := le_antisymm Subgroup.ohm_le_self fun x hx =>
    Subgroup.mem_ohm_of_pow_eq_one hx (by
      rw [pow_one]
      have hpow : (⟨x, hx⟩ : P.1) ^ Nat.card ↥P.1 = 1 := pow_card_eq_one'
      rw [hPcard] at hpow
      exact congrArg Subtype.val hpow)
  have hcard : Nat.card (PosetPiZero (Gamma_p (Equiv.Perm (Fin 3)) 3)) = 3 := by
    rw [theoremB_card_of_unique_order_p P huniq, hohm,
      Subgroup.normalizer_eq_top_iff.mpr hPnorm, Subgroup.index_top, mul_one]
  exact ⟨huniq, (posetDisconnected_def _).mpr (by omega), hcard⟩

/-- Non-vacuity witness for both branches of the `Γ_p(G)` disconnectedness characterization on
`S_3` with `p = 2` (unique order-`2` subgroup in a Sylow `2`-subgroup and a strongly `2`-embedded
subgroup). -/
theorem theoremB_witness_symm_three_p2 (P : Sylow 2 (Equiv.Perm (Fin 3))) :
    (∃! H : Subgroup P, Nat.card ↥H = 2) ∧
    (∃ M : Subgroup (Equiv.Perm (Fin 3)),
      IsStronglyPEmbedded (Equiv.Perm (Fin 3)) 2 1 M) ∧
    PosetDisconnected (Gamma_p (Equiv.Perm (Fin 3)) 2) ∧
    Nat.card (PosetPiZero (Gamma_p (Equiv.Perm (Fin 3)) 2)) = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := Equiv.Perm (Fin 3)
  have hPcard : Nat.card ↥P.1 = 2 := by
    rw [P.card_eq_multiplicity, perm_fin3_card]
    have hfac : (6 : ℕ).factorization 2 = 1 := by
      have : (6 : ℕ) = 2 * 3 := by norm_num
      rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
      have h32 : (3 : ℕ).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      omega
    rw [hfac, pow_one]
  have huniq : ∃! H : Subgroup P, Nat.card ↥H = 2 :=
    ⟨⊤, by dsimp only; rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hPcard],
      fun H hH => subgroup_eq_top_of_card_eq (hH.trans hPcard.symm)⟩
  have hnotnorm : ¬ P.1.Normal := by
    intro hnorm
    have hall : ∀ x : G, x ^ 2 = 1 → x ∈ P.1 := fun x hx => by
      have hx2 : IsPGroup 2 (Subgroup.zpowers x) := by
        refine IsPGroup.of_card (n := if x = 1 then 0 else 1) ?_
        rw [Nat.card_zpowers]
        split_ifs with h1
        · subst h1; simp
        · rw [pow_one]; exact orderOf_eq_prime hx h1
      obtain ⟨Q, hQ⟩ := hx2.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
      have hQP : Q.1 = P.1 := by
        ext y
        rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
          MulAut.smul_def, MulAut.conj_inv_apply]
        exact ⟨fun hy => by
          have := hnorm.conj_mem _ hy g; simpa [mul_assoc] using this,
          fun hy => by
            have := hnorm.conj_mem _ hy g⁻¹; simpa [mul_assoc] using this⟩
      rw [← hQP]
      exact hQ (Subgroup.mem_zpowers x)
    let s1 : G := Equiv.swap 0 1
    let s2 : G := Equiv.swap 0 2
    have hs1 : s1 ∈ P.1 := hall s1 (by rw [sq, Equiv.swap_mul_self])
    have hs2 : s2 ∈ P.1 := hall s2 (by rw [sq, Equiv.swap_mul_self])
    let _ := Fintype.ofFinite P.1
    have hfc : Fintype.card P.1 = 2 := by rwa [← Nat.card_eq_fintype_card]
    have h3 : ({(1 : P.1), ⟨s1, hs1⟩, ⟨s2, hs2⟩} : Finset P.1).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · intro h; simp only [Finset.mem_singleton, Subtype.ext_iff] at h
        exact (by decide : s1 ≠ s2) h
      · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h
        rcases h with h1 | h2
        · exact (by decide : (1 : G) ≠ s1) h1
        · exact (by decide : (1 : G) ≠ s2) h2
    have hle : ({(1 : P.1), ⟨s1, hs1⟩, ⟨s2, hs2⟩} : Finset P.1).card ≤ 2 :=
      (Finset.card_le_univ _).trans_eq hfc
    omega
  have hnorm_eq : Subgroup.normalizer (P.1 : Set G) = P.1 := by
    have hle : P.1 ≤ Subgroup.normalizer (P.1 : Set G) := Subgroup.le_normalizer
    have h2dvd : 2 ∣ Nat.card ↥(Subgroup.normalizer (P.1 : Set G)) := by
      calc 2 = Nat.card ↥P.1 := hPcard.symm
        _ = Nat.card ↥(P.1.subgroupOf (Subgroup.normalizer (P.1 : Set G))) :=
            (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).symm
        _ ∣ Nat.card ↥(Subgroup.normalizer (P.1 : Set G)) := Subgroup.card_subgroup_dvd_card _
    have hdvd6 : Nat.card ↥(Subgroup.normalizer (P.1 : Set G)) ∣ 6 :=
      perm_fin3_card ▸ Subgroup.card_subgroup_dvd_card _
    have hcard_norm : Nat.card ↥(Subgroup.normalizer (P.1 : Set G)) = 2 := by
      have hle6 := Nat.le_of_dvd (by decide : 0 < 6) hdvd6
      by_contra hne2
      have h6 : Nat.card ↥(Subgroup.normalizer (P.1 : Set G)) = 6 := by
        interval_cases h : Nat.card ↥(Subgroup.normalizer (P.1 : Set G)) <;> simp_all
      exact hnotnorm (Subgroup.normalizer_eq_top_iff.mp
        (subgroup_eq_top_of_card_eq (h6.trans perm_fin3_card.symm)))
    have hsub_top : P.1.subgroupOf (Subgroup.normalizer (P.1 : Set G)) = ⊤ :=
      subgroup_eq_top_of_card_eq (by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hPcard, hcard_norm])
    exact le_antisymm
      (fun x hx => (hsub_top.symm ▸ trivial :
        (⟨x, hx⟩ : Subgroup.normalizer (P.1 : Set G)) ∈ P.1.subgroupOf _)) hle
  have hstrong : IsStronglyPEmbedded G 2 1 P.1 := by
    rw [isStronglyPEmbedded_iff]
    refine ⟨fun htop => by
        have : Nat.card ↥P.1 = 6 := by
          rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, perm_fin3_card]
        omega,
      by rw [pow_one, hPcard], fun x hx hdvd => ?_⟩
    rw [pow_one] at hdvd
    have hle2 : Nat.card ↥(P.1 ⊓ conjSubgroup P.1 x) ≤ 2 :=
      (Subgroup.card_le_of_le inf_le_left).trans_eq hPcard
    have h2 : Nat.card ↥(P.1 ⊓ conjSubgroup P.1 x) = 2 :=
      le_antisymm hle2 (Nat.le_of_dvd Nat.card_pos hdvd)
    have hinf_eq : P.1 ⊓ conjSubgroup P.1 x = P.1 := by
      have hsub_top : (P.1 ⊓ conjSubgroup P.1 x).subgroupOf P.1 = ⊤ :=
        subgroup_eq_top_of_card_eq (by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv, h2, hPcard])
      exact le_antisymm inf_le_left fun y hy =>
        (hsub_top.symm ▸ trivial : (⟨y, hy⟩ : P.1) ∈ (P.1 ⊓ conjSubgroup P.1 x).subgroupOf P.1)
    have hconj_eq : conjSubgroup P.1 x = P.1 := by
      have hle : P.1 ≤ conjSubgroup P.1 x := hinf_eq.symm.le.trans inf_le_right
      have hsub_top : P.1.subgroupOf (conjSubgroup P.1 x) = ⊤ :=
        subgroup_eq_top_of_card_eq (by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, natCard_conjSubgroup])
      exact le_antisymm
        (fun y hy => (hsub_top.symm ▸ trivial :
          (⟨y, hy⟩ : conjSubgroup P.1 x) ∈ P.1.subgroupOf (conjSubgroup P.1 x))) hle
    exact hx (hnorm_eq ▸ mem_normalizer_iff_conjSubgroup_eq.mpr hconj_eq)
  have hohm : P.1.ohm 2 1 = P.1 := le_antisymm Subgroup.ohm_le_self fun x hx =>
    Subgroup.mem_ohm_of_pow_eq_one hx (by
      rw [pow_one]
      have hpow : (⟨x, hx⟩ : P.1) ^ Nat.card ↥P.1 = 1 := pow_card_eq_one'
      rw [hPcard] at hpow
      exact congrArg Subtype.val hpow)
  have hPidx : P.1.index = 3 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    (by have := P.1.index_mul_card; rw [hPcard, perm_fin3_card] at this; linarith)
  have hcard : Nat.card (PosetPiZero (Gamma_p G 2)) = 6 := by
    rw [theoremB_card_of_unique_order_p P huniq, hohm, hnorm_eq, hPidx]
  have hdisc : PosetDisconnected (Gamma_p G 2) :=
    (posetDisconnected_def _).mpr (by rw [hcard]; decide)
  exact ⟨huniq, ⟨P.1, hstrong⟩, hdisc, hcard⟩

end NonVacuityWitnesses

end Papers.arxiv_2512_22410
