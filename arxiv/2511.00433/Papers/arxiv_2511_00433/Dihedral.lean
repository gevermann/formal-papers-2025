module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Automorphic Subgroups of Finite Groups", arXiv:2511.00433,
   https://arxiv.org/abs/2511.00433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.DivisorLattice
public import Papers.arxiv_2511_00433.Defs
public import Papers.arxiv_2511_00433.GeneralPoset
public import Papers.arxiv_2511_00433.DihedralSubgroups
public import Papers.arxiv_2511_00433.DihedralAutomorphisms

/-!
# Lattice Structure, Prime-Power Families, and Distributivity for $\mathrm{AutCl}(D_n)$

This module formalizes the lattice-theoretic results for finite dihedral groups `DihedralGroup n`
($n \ge 1$) from Ballal and Halder (`arXiv:2511.00433`, Section 2):

1. **Lattice structure and explicit join/meet formulas (Theorem 2.4 & Remark 4)**:
   - Explicit `Lattice` structure `AutCl.dihedralLattice` on $\mathrm{AutCl}(D_n)$ for all
     $n \ge 1$, together with $\mathrm{AutCl}(D_1) \simeq_o C_2$ and
     $\mathrm{AutCl}(D_2) \simeq_o C_3$.
   - Collapse of Type (2) reflection classes (`AutCl.mk_dihedralType2Subgroup_eq_zero`) and
     explicit join/meet formulas for all four pairs of Type (1) and Type (2) classes when
     $n \ge 3$.
2. **Explicit lattice types for $D_{p^\alpha}$ and $D_{p_1 p_2}$ (Theorem 2.5)**:
   - $\mathrm{AutCl}(D_{2^1}) \simeq_o C_3$ (`AutCl.dihedralTwoPowOneOrderIsoFinThree`),
   - $\mathrm{AutCl}(D_p) \simeq_o M_2$ (`AutCl.dihedralPrimeOrderIsoProdFinTwo`,
     `AutCl.dihedralPrimeOrderIsoBoolProd`, and `AutCl.dihedralPrimePowOneOrderIsoBoolProd`)
     for odd primes $p$,
   - $\mathrm{AutCl}(D_{p^\alpha}) \simeq_o T(p_1^\alpha p_2)$ of cardinality $2(\alpha + 1)$
     (`AutCl.dihedralPrimePowOrderIsoDivisors`, `AutCl.card_dihedralPrimePow`) for $\alpha \ge 2$,
   - $\mathrm{AutCl}(D_{p_1 p_2}) \simeq_o \wp(\{0, 1, 2\})$
     (`AutCl.dihedralProdPrimesOrderIsoFinset`) for distinct primes $p_1 \ne p_2$.
3. **Distributivity and modularity (Theorems 2.7 & 2.8, Corollary 2.8.1)**:
   - Absence of $N_5$ and $M_3$ sublattices (`AutCl.dihedral_not_exists_sublattice_pentagon`,
     `AutCl.dihedral_not_exists_sublattice_diamond`), yielding `AutCl.dihedralDistribLattice` and
     `AutCl.dihedral_isModularLattice` for all $n \ge 1$.
4. **Unconditional non-degenerate witnesses**:
   - Concrete witnesses on $D_{12}$, $D_6$, and $D_3$ (including complementation transfer via
     Theorem 2.2 on $D_3$).
-/

public section

namespace Papers.arxiv_2511_00433

open PaperLib

/-! ### 1. Lattice Structure and Meet/Join Formulas (Theorem 2.4 & Remark 4) -/

section LatticeStructure

/-- Order isomorphism $\mathrm{AutCl}(D_1) \simeq_o C_2$ (`Fin 2`). -/
noncomputable def AutCl.dihedralOneOrderIsoFinTwo :
    AutCl (DihedralGroup 1) ≃o Fin 2 := by
  have hcard1 : Nat.card (DihedralGroup 1) = 2 := by
    rw [DihedralGroup.nat_card]
  let toFin : AutCl (DihedralGroup 1) → Fin 2 := fun x ↦
    if AutCl.natCard x ≤ 1 then 0 else 1
  let invFin : Fin 2 → AutCl (DihedralGroup 1)
    | 0 => AutCl.mk ⊥
    | 1 => AutCl.mk ⊤
  have hinv_card : ∀ i : Fin 2, AutCl.natCard (invFin i) = if i = 0 then 1 else 2 := by
    intro i
    fin_cases i <;> dsimp [invFin]
    · rw [Subgroup.card_bot]
    · rw [Subgroup.card_top, hcard1]
  have hdvd2 : ∀ H : Subgroup (DihedralGroup 1), Nat.card H = 1 ∨ Nat.card H = 2 := by
    intro H
    have hd := H.card_subgroup_dvd_card
    rw [hcard1] at hd
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hle : Nat.card H ≤ 2 := Nat.le_of_dvd (by decide) hd
    interval_cases h : Nat.card H <;> simp_all
  have hleft : Function.LeftInverse invFin toFin := by
    intro x
    induction x using Quotient.inductionOn with
    | h H =>
      change invFin (toFin (AutCl.mk H)) = AutCl.mk H
      rcases hdvd2 H with h1 | h2
      · have hto : toFin (AutCl.mk H) = 0 := by simp [toFin, h1]
        rw [hto]; dsimp [invFin]; rw [Subgroup.card_eq_one.mp h1]
      · have hto : toFin (AutCl.mk H) = 1 := by simp [toFin, h2]
        rw [hto]; dsimp [invFin]; rw [Subgroup.eq_top_of_card_eq H (h2.trans hcard1.symm)]
  have hright : Function.RightInverse invFin toFin := by
    intro i
    fin_cases i <;> simp [toFin, hinv_card]
  have hmono : Monotone invFin := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [invFin]
  refine
    { toEquiv := ⟨toFin, invFin, hleft, hright⟩
      map_rel_iff' := ?_ }
  intro x y
  constructor
  · intro hxy
    have hle := hmono hxy
    change invFin (toFin x) ≤ invFin (toFin y) at hle
    rwa [hleft x, hleft y] at hle
  · intro hxy
    have hcard := AutCl.natCard_le_of_le hxy
    dsimp [toFin]
    split_ifs <;> omega

/-- Explicit group isomorphism $D_2 \simeq^* \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def dihedralTwoMulEquivKleinFour :
    DihedralGroup 2 ≃* Multiplicative (ZMod 2 × ZMod 2) where
  toFun
    | .r i => Multiplicative.ofAdd (i, 0)
    | .sr i => Multiplicative.ofAdd (i, 1)
  invFun p :=
    if (Multiplicative.toAdd p).2 = 0 then DihedralGroup.r (Multiplicative.toAdd p).1
    else DihedralGroup.sr (Multiplicative.toAdd p).1
  left_inv := by
    rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl

/-- Order isomorphism $\mathrm{AutCl}(D_2) \simeq_o C_3$ (`Fin 3`). -/
noncomputable def AutCl.dihedralTwoOrderIsoFinThree :
    AutCl (DihedralGroup 2) ≃o Fin 3 :=
  (AutCl.orderIsoOfMulEquiv dihedralTwoMulEquivKleinFour).trans AutCl.kleinFourOrderIsoFinThree

/-- Explicit `Lattice` structure on $\mathrm{AutCl}(D_n)$ for all $n \ge 1$ (Theorem 2.4). -/
@[instance_reducible]
noncomputable def AutCl.dihedralLattice (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    Lattice (AutCl (DihedralGroup n)) :=
  if h1 : n = 1 then
    h1 ▸ latticeOfOrderIso AutCl.dihedralOneOrderIsoFinTwo
  else if h2 : n = 2 then
    h2 ▸ latticeOfOrderIso AutCl.dihedralTwoOrderIsoFinThree
  else
    latticeOfOrderIso (AutCl.dihedralOrderIso n (by omega))

/-- The lattice structure `AutCl.dihedralLattice n hn` extends `AutCl.instPartialOrder`. -/
theorem AutCl.dihedralLattice_toPartialOrder (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    (AutCl.dihedralLattice n hn).toPartialOrder = AutCl.instPartialOrder := by
  by_cases h1 : n = 1
  · subst h1; unfold AutCl.dihedralLattice; rfl
  · by_cases h2 : n = 2
    · subst h2; unfold AutCl.dihedralLattice; rfl
    · unfold AutCl.dihedralLattice; rw [dite_eq_right h1, dite_eq_right h2]; rfl

/-- Existence of a lattice structure on $\mathrm{AutCl}(D_n)$ for all $n \ge 1$ (Theorem 2.4). -/
theorem AutCl.dihedralNonemptyLattice (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    Nonempty (Lattice (AutCl (DihedralGroup n))) :=
  ⟨AutCl.dihedralLattice n hn⟩

/-- For $n \ge 3$, `AutCl.dihedralLattice` coincides with the lattice induced by
`AutCl.dihedralOrderIso n hn`. -/
theorem dihedralLattice_eq_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    AutCl.dihedralLattice n (by omega) = latticeOfOrderIso (AutCl.dihedralOrderIso n hn) := by
  unfold AutCl.dihedralLattice
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Every Type (2) class $[\langle r^d, r^i s \rangle]$ collapses to the canonical representative
$[\langle r^d, s \rangle]$ (Remark 4). -/
theorem AutCl.mk_dihedralType2Subgroup_eq_zero {n d i : ℕ} :
    AutCl.mk (dihedralType2Subgroup n d i) = AutCl.mk (dihedralType2Subgroup n d 0) :=
  AutCl.mk_eq_mk_iff.mpr (autRel_dihedralType2Subgroup_zero n d i)

/-- Every generator-form Type (2) class $[\langle r^d, r^i s \rangle]$ collapses to
$[\langle r^d, s \rangle]$ (Remark 4). -/
theorem AutCl.mk_dihedralType2GenSubgroup_eq_zero {n d i : ℕ} :
    AutCl.mk (dihedralType2GenSubgroup n d i) = AutCl.mk (dihedralType2GenSubgroup n d 0) := by
  refine AutCl.mk_eq_mk_iff.mpr
    ⟨dihedralAutOfAffine n ⟨Multiplicative.ofAdd (i : ZMod n), 1⟩, ?_⟩
  rw [dihedralType2GenSubgroup_def, dihedralType2GenSubgroup_def, MonoidHom.map_closure,
    Set.image_pair]
  simp [dihedralAutOfAffine_r, dihedralAutOfAffine_sr, DihedralGroup.r_mul_sr]

private lemma dihedralOrderIso_mk_zpowers {n d : ℕ} [NeZero n] (hn : 3 ≤ n) (hd : d ∣ n) :
    AutCl.dihedralOrderIso n hn
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d : ℕ) : ZMod n)))) =
    (⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩⟩, false) :=
  (AutCl.dihedralOrderIso n hn).eq_symm_apply.mp rfl

private lemma dihedralOrderIso_mk_dihedralSubgroup {n d : ℕ} [NeZero n] (hn : 3 ≤ n) (hd : d ∣ n) :
    AutCl.dihedralOrderIso n hn (AutCl.mk (DihedralGroup.dihedralSubgroup n d 0)) =
    (⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩⟩, true) :=
  (AutCl.dihedralOrderIso n hn).eq_symm_apply.mp rfl

/-- Explicit join of two Type (1) classes in $\mathrm{AutCl}(D_n)$ ($n \ge 3$):
$[\langle r^{n/d_1} \rangle] \vee' [\langle r^{n/d_2} \rangle] =
[\langle r^{n / \mathrm{lcm}(d_1, d_2)} \rangle]$. -/
theorem AutCl.dihedral_sup_type1_type1 {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) :
    @Max.max (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n (by omega)).toMax
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n))))
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₂ : ℕ) : ZMod n)))) =
    AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / Nat.lcm d₁ d₂ : ℕ) : ZMod n))) := by
  rw [dihedralLattice_eq_of_three_le hn]
  let e := AutCl.dihedralOrderIso n hn
  apply e.injective
  change e (e.symm (e _ ⊔ e _)) = _
  rw [e.apply_symm_apply, dihedralOrderIso_mk_zpowers hn hd₁,
    dihedralOrderIso_mk_zpowers hn hd₂, dihedralOrderIso_mk_zpowers hn (Nat.lcm_dvd hd₁ hd₂)]
  rfl

/-- Explicit meet of two Type (1) classes in $\mathrm{AutCl}(D_n)$ ($n \ge 3$):
$[\langle r^{n/d_1} \rangle] \wedge' [\langle r^{n/d_2} \rangle] =
[\langle r^{n / \gcd(d_1, d_2)} \rangle]$. -/
theorem AutCl.dihedral_inf_type1_type1 {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) :
    @Min.min (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n (by omega)).toMin
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n))))
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₂ : ℕ) : ZMod n)))) =
    AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / Nat.gcd d₁ d₂ : ℕ) : ZMod n))) := by
  rw [dihedralLattice_eq_of_three_le hn]
  let e := AutCl.dihedralOrderIso n hn
  apply e.injective
  change e (e.symm (e _ ⊓ e _)) = _
  rw [e.apply_symm_apply, dihedralOrderIso_mk_zpowers hn hd₁,
    dihedralOrderIso_mk_zpowers hn hd₂,
    dihedralOrderIso_mk_zpowers hn ((Nat.gcd_dvd_left d₁ d₂).trans hd₁)]
  rfl

/-- Explicit join of a Type (1) class and a reflection-only Type (2) class
$[\langle r^j s \rangle]$ in $\mathrm{AutCl}(D_n)$ ($n \ge 3$):
$[\langle r^{n/d_1} \rangle] \vee' [\langle r^j s \rangle] = [\langle r^{n/d_1}, s \rangle]$. -/
theorem AutCl.dihedral_sup_type1_refl {n d₁ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (j : ZMod n) :
    @Max.max (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n (by omega)).toMax
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n))))
      (AutCl.mk (DihedralGroup.dihedralSubgroup n 1 j)) =
    AutCl.mk (DihedralGroup.dihedralSubgroup n d₁ 0) := by
  rw [AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n 1 j),
    dihedralLattice_eq_of_three_le hn]
  let e := AutCl.dihedralOrderIso n hn
  apply e.injective
  change e (e.symm (e _ ⊔ e _)) = _
  rw [e.apply_symm_apply, dihedralOrderIso_mk_zpowers hn hd₁,
    dihedralOrderIso_mk_dihedralSubgroup hn (one_dvd n),
    dihedralOrderIso_mk_dihedralSubgroup hn hd₁]
  ext
  · exact Nat.lcm_one_right d₁
  · rfl

/-- Explicit meet of a Type (1) class and a reflection-only Type (2) class
$[\langle r^j s \rangle]$ in $\mathrm{AutCl}(D_n)$ ($n \ge 3$):
$[\langle r^{n/d_1} \rangle] \wedge' [\langle r^j s \rangle] = [\bot]$. -/
theorem AutCl.dihedral_inf_type1_refl {n d₁ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (j : ZMod n) :
    @Min.min (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n (by omega)).toMin
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n))))
      (AutCl.mk (DihedralGroup.dihedralSubgroup n 1 j)) =
    AutCl.mk ⊥ := by
  rw [AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n 1 j),
    dihedralLattice_eq_of_three_le hn]
  let e := AutCl.dihedralOrderIso n hn
  apply e.injective
  have hbot_eq : (⊥ : Subgroup (DihedralGroup n)) =
      Subgroup.zpowers (DihedralGroup.r ((n / 1 : ℕ) : ZMod n)) := by
    rw [Nat.div_one, ZMod.natCast_self, DihedralGroup.r_zero, Subgroup.zpowers_one_eq_bot]
  change e (e.symm (e _ ⊓ e _)) = _
  rw [e.apply_symm_apply, dihedralOrderIso_mk_zpowers hn hd₁,
    dihedralOrderIso_mk_dihedralSubgroup hn (one_dvd n), hbot_eq,
    dihedralOrderIso_mk_zpowers hn (one_dvd n)]
  ext
  · exact Nat.gcd_one_right d₁
  · rfl

/-- Explicit join of a Type (1) class and a Type (2) class in $\mathrm{AutCl}(D_n)$ ($n \ge 3$):
$[\langle r^{n/d_1} \rangle] \vee' [\langle r^{n/d_2}, r^j s \rangle] =
[\langle r^{n / \mathrm{lcm}(d_1, d_2)}, s \rangle]$. -/
theorem AutCl.dihedral_sup_type1_type2 {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (j : ZMod n) :
    @Max.max (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n (by omega)).toMax
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n))))
      (AutCl.mk (DihedralGroup.dihedralSubgroup n d₂ j)) =
    AutCl.mk (DihedralGroup.dihedralSubgroup n (Nat.lcm d₁ d₂) 0) := by
  rw [AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n d₂ j),
    dihedralLattice_eq_of_three_le hn]
  let e := AutCl.dihedralOrderIso n hn
  apply e.injective
  change e (e.symm (e _ ⊔ e _)) = _
  rw [e.apply_symm_apply, dihedralOrderIso_mk_zpowers hn hd₁,
    dihedralOrderIso_mk_dihedralSubgroup hn hd₂,
    dihedralOrderIso_mk_dihedralSubgroup hn (Nat.lcm_dvd hd₁ hd₂)]
  rfl

/-- Explicit meet of a Type (1) class and a Type (2) class in $\mathrm{AutCl}(D_n)$ ($n \ge 3$):
$[\langle r^{n/d_1} \rangle] \wedge' [\langle r^{n/d_2}, r^j s \rangle] =
[\langle r^{n / \gcd(d_1, d_2)} \rangle]$. -/
theorem AutCl.dihedral_inf_type1_type2 {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (j : ZMod n) :
    @Min.min (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n (by omega)).toMin
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / d₁ : ℕ) : ZMod n))))
      (AutCl.mk (DihedralGroup.dihedralSubgroup n d₂ j)) =
    AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((n / Nat.gcd d₁ d₂ : ℕ) : ZMod n))) := by
  rw [AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n d₂ j),
    dihedralLattice_eq_of_three_le hn]
  let e := AutCl.dihedralOrderIso n hn
  apply e.injective
  change e (e.symm (e _ ⊓ e _)) = _
  rw [e.apply_symm_apply, dihedralOrderIso_mk_zpowers hn hd₁,
    dihedralOrderIso_mk_dihedralSubgroup hn hd₂,
    dihedralOrderIso_mk_zpowers hn ((Nat.gcd_dvd_left d₁ d₂).trans hd₁)]
  rfl

/-- Explicit join of two Type (2) classes in $\mathrm{AutCl}(D_n)$ ($n \ge 3$):
$[\langle r^{n/d_1}, r^{j_1} s \rangle] \vee' [\langle r^{n/d_2}, r^{j_2} s \rangle] =
[\langle r^{n / \mathrm{lcm}(d_1, d_2)}, s \rangle]$. -/
theorem AutCl.dihedral_sup_type2_type2 {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (j₁ j₂ : ZMod n) :
    @Max.max (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n (by omega)).toMax
      (AutCl.mk (DihedralGroup.dihedralSubgroup n d₁ j₁))
      (AutCl.mk (DihedralGroup.dihedralSubgroup n d₂ j₂)) =
    AutCl.mk (DihedralGroup.dihedralSubgroup n (Nat.lcm d₁ d₂) 0) := by
  rw [AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n d₁ j₁),
    AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n d₂ j₂),
    dihedralLattice_eq_of_three_le hn]
  let e := AutCl.dihedralOrderIso n hn
  apply e.injective
  change e (e.symm (e _ ⊔ e _)) = _
  rw [e.apply_symm_apply, dihedralOrderIso_mk_dihedralSubgroup hn hd₁,
    dihedralOrderIso_mk_dihedralSubgroup hn hd₂,
    dihedralOrderIso_mk_dihedralSubgroup hn (Nat.lcm_dvd hd₁ hd₂)]
  rfl

/-- Explicit meet of two Type (2) classes in $\mathrm{AutCl}(D_n)$ ($n \ge 3$):
$[\langle r^{n/d_1}, r^{j_1} s \rangle] \wedge' [\langle r^{n/d_2}, r^{j_2} s \rangle] =
[\langle r^{n / \gcd(d_1, d_2)}, s \rangle]$. -/
theorem AutCl.dihedral_inf_type2_type2 {n d₁ d₂ : ℕ} [NeZero n] (hn : 3 ≤ n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (j₁ j₂ : ZMod n) :
    @Min.min (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n (by omega)).toMin
      (AutCl.mk (DihedralGroup.dihedralSubgroup n d₁ j₁))
      (AutCl.mk (DihedralGroup.dihedralSubgroup n d₂ j₂)) =
    AutCl.mk (DihedralGroup.dihedralSubgroup n (Nat.gcd d₁ d₂) 0) := by
  rw [AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n d₁ j₁),
    AutCl.mk_eq_mk_iff.mpr (autRel_dihedralSubgroup_zero n d₂ j₂),
    dihedralLattice_eq_of_three_le hn]
  let e := AutCl.dihedralOrderIso n hn
  apply e.injective
  change e (e.symm (e _ ⊓ e _)) = _
  rw [e.apply_symm_apply, dihedralOrderIso_mk_dihedralSubgroup hn hd₁,
    dihedralOrderIso_mk_dihedralSubgroup hn hd₂,
    dihedralOrderIso_mk_dihedralSubgroup hn ((Nat.gcd_dvd_left d₁ d₂).trans hd₁)]
  rfl

end LatticeStructure

/-! ### 2. Explicit Lattice Types for $D_{p^\alpha}$ and $D_{p_1 p_2}$ (Theorem 2.5) -/

section PrimePowerFamilies

private noncomputable def finTwoOrderIsoBool : Fin 2 ≃o Bool where
  toFun i := decide (i = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro (_ | _) <;> rfl
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

private noncomputable def primePowMulPrimeOrderIsoProd {p₁ p₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) (α : ℕ) :
    Order.DivisorLattice (p₁ ^ α * p₂) ≃o Fin (α + 1) × Bool :=
  have hcop : Nat.Coprime (p₁ ^ α) p₂ :=
    ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow_left α
  (Order.DivisorLattice.prodOrderIsoMul (pow_pos hp₁.pos α) hp₂.pos hcop).symm.trans
    (orderIsoProdCongr (Order.DivisorLattice.primePowOrderIsoFin hp₁ α)
      ((Order.DivisorLattice.orderIsoOfEq (pow_one p₂).symm).trans
        ((Order.DivisorLattice.primePowOrderIsoFin hp₂ 1).trans finTwoOrderIsoBool)))

private noncomputable def prodPrimesOrderIsoBoolProd {p₁ p₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) :
    Order.DivisorLattice (p₁ * p₂) ≃o Bool × Bool :=
  ((Order.DivisorLattice.orderIsoOfEq (by rw [pow_one])).trans
    (primePowMulPrimeOrderIsoProd hp₁ hp₂ hne 1)).trans
    (orderIsoProdCongr finTwoOrderIsoBool (OrderIso.refl Bool))

/-- For $p = 2$ and $\alpha = 1$, $\mathrm{AutCl}(D_{2^1}) \simeq_o C_3$ (`Fin 3`). -/
noncomputable def AutCl.dihedralTwoPowOneOrderIsoFinThree :
    AutCl (DihedralGroup (2 ^ 1)) ≃o Fin 3 :=
  AutCl.dihedralTwoOrderIsoFinThree

/-- For an odd prime $p$ (`p ≠ 2`), $\mathrm{AutCl}(D_p) \simeq_o M_2$ (`Fin 2 × Fin 2`). -/
noncomputable def AutCl.dihedralPrimeOrderIsoProdFinTwo {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (hp2 : p ≠ 2) :
    AutCl (DihedralGroup p) ≃o Fin 2 × Fin 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  exact (AutCl.dihedralOrderIso p hp3).trans
    (orderIsoProdCongr
      ((Order.DivisorLattice.orderIsoOfEq (pow_one p).symm).trans
        (Order.DivisorLattice.primePowOrderIsoFin hp 1))
      finTwoOrderIsoBool.symm)

/-- For an odd prime $p$ (`p ≠ 2`), $\mathrm{AutCl}(D_p) \simeq_o M_2$ (`Bool × Bool`). -/
noncomputable def AutCl.dihedralPrimeOrderIsoBoolProd {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (hp2 : p ≠ 2) :
    AutCl (DihedralGroup p) ≃o Bool × Bool := by
  exact (AutCl.dihedralPrimeOrderIsoProdFinTwo hp hp2).trans
    (orderIsoProdCongr finTwoOrderIsoBool finTwoOrderIsoBool)

/-- For an odd prime $p$ (`p ≠ 2`) and $\alpha = 1$, $\mathrm{AutCl}(D_{p^1}) \simeq_o M_2$
(`Bool × Bool`). -/
noncomputable def AutCl.dihedralPrimePowOneOrderIsoBoolProd {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (hp2 : p ≠ 2) :
    AutCl (DihedralGroup (p ^ 1)) ≃o Bool × Bool :=
  (AutCl.orderIsoOfMulEquiv
    (MulEquiv.cast (M := DihedralGroup) (pow_one p))).trans
    (AutCl.dihedralPrimeOrderIsoBoolProd hp hp2)

/-- For any prime $p$, $\alpha \ge 2$, and any distinct primes $p_1 \ne p_2$,
$\mathrm{AutCl}(D_{p^\alpha}) \simeq_o T(p_1^\alpha p_2)$. -/
noncomputable def AutCl.dihedralPrimePowOrderIsoDivisors {p α p₁ p₂ : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hα : 2 ≤ α) (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) :
    AutCl (DihedralGroup (p ^ α)) ≃o Order.DivisorLattice (p₁ ^ α * p₂) := by
  have hpα : 3 ≤ p ^ α := by
    have h1 : 2 ^ 2 ≤ p ^ α := (Nat.pow_le_pow_left hp.two_le 2).trans
      (Nat.pow_le_pow_right hp.pos hα)
    omega
  exact ((AutCl.dihedralOrderIso (p ^ α) hpα).trans
    (orderIsoProdCongr (Order.DivisorLattice.primePowOrderIsoFin hp α) (OrderIso.refl Bool))).trans
    (primePowMulPrimeOrderIsoProd hp₁ hp₂ hne α).symm

/-- For any prime $p$ and $\alpha \ge 2$, $\mathrm{AutCl}(D_{p^\alpha})$ has cardinality
$2(\alpha + 1)$. -/
theorem AutCl.card_dihedralPrimePow {p α : ℕ} [NeZero p] (hp : Nat.Prime p) (hα : 2 ≤ α) :
    Fintype.card (AutCl (DihedralGroup (p ^ α))) = 2 * (α + 1) := by
  have hpα : 3 ≤ p ^ α := by
    have h1 : 2 ^ 2 ≤ p ^ α := (Nat.pow_le_pow_left hp.two_le 2).trans
      (Nat.pow_le_pow_right hp.pos hα)
    omega
  let e := (AutCl.dihedralOrderIso (p ^ α) hpα).trans
    (orderIsoProdCongr (Order.DivisorLattice.primePowOrderIsoFin hp α) (OrderIso.refl Bool))
  rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    mul_comm]

/-- For distinct primes $p_1 \ne p_2$, $\mathrm{AutCl}(D_{p_1 p_2})$ is order-isomorphic to the
power set lattice `Finset (Fin 3)` ($\wp(\{0, 1, 2\})$). -/
noncomputable def AutCl.dihedralProdPrimesOrderIsoFinset {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂]
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) :
    AutCl (DihedralGroup (p₁ * p₂)) ≃o Finset (Fin 3) := by
  have hprod3 : 3 ≤ p₁ * p₂ := by
    have h1 := hp₁.two_le
    have h2 := hp₂.two_le
    nlinarith
  let eFinset : (Bool × Bool) × Bool ≃o Finset (Fin 3) :=
    { toFun := fun ⟨⟨b₀, b₁⟩, b₂⟩ ↦
        (if b₀ then {0} else ∅) ∪ (if b₁ then {1} else ∅) ∪ (if b₂ then {2} else ∅)
      invFun := fun S ↦ ((decide (0 ∈ S), decide (1 ∈ S)), decide (2 ∈ S))
      left_inv := by rintro ⟨⟨_ | _, _ | _⟩, _ | _⟩ <;> decide
      right_inv := by
        intro S
        ext k
        fin_cases k <;> by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
          by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2]
      map_rel_iff' := by
        rintro ⟨⟨b₀, b₁⟩, b₂⟩ ⟨⟨c₀, c₁⟩, c₂⟩
        cases b₀ <;> cases c₀ <;> cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;> decide }
  exact ((AutCl.dihedralOrderIso (p₁ * p₂) hprod3).trans
    (orderIsoProdCongr (prodPrimesOrderIsoBoolProd hp₁ hp₂ hne)
      (OrderIso.refl Bool))).trans eFinset

end PrimePowerFamilies

/-! ### 3. $N_5$-Freeness, $M_3$-Freeness, Distributivity, and Modularity (Theorems 2.7–2.8) -/

section DistributivityAndModularity

/-- For every positive integer $n \ge 1$, the lattice $\mathrm{AutCl}(D_n)$ contains no
sublattice isomorphic to the pentagon $N_5$ (Theorem 2.7). -/
theorem AutCl.dihedral_not_exists_sublattice_pentagon (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    let _ : Lattice (AutCl (DihedralGroup n)) := AutCl.dihedralLattice n hn
    ¬ ∃ S : Sublattice (AutCl (DihedralGroup n)), Nonempty (S ≃o PentagonN5) := by
  by_cases h1 : n = 1
  · subst h1
    exact not_exists_sublattice_pentagon_of_orderIso AutCl.dihedralOneOrderIsoFinTwo
  · by_cases h2 : n = 2
    · subst h2
      exact not_exists_sublattice_pentagon_of_orderIso AutCl.dihedralTwoOrderIsoFinThree
    · rw [dihedralLattice_eq_of_three_le (by omega)]
      exact not_exists_sublattice_pentagon_of_orderIso (AutCl.dihedralOrderIso n (by omega))

/-- For every positive integer $n \ge 1$, the lattice $\mathrm{AutCl}(D_n)$ contains no
sublattice isomorphic to the diamond $M_3$ (Theorem 2.8). -/
theorem AutCl.dihedral_not_exists_sublattice_diamond (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    let _ : Lattice (AutCl (DihedralGroup n)) := AutCl.dihedralLattice n hn
    ¬ ∃ S : Sublattice (AutCl (DihedralGroup n)), Nonempty (S ≃o ModularM (Fin 3)) := by
  by_cases h1 : n = 1
  · subst h1
    exact not_exists_sublattice_diamond_of_orderIso AutCl.dihedralOneOrderIsoFinTwo
  · by_cases h2 : n = 2
    · subst h2
      exact not_exists_sublattice_diamond_of_orderIso AutCl.dihedralTwoOrderIsoFinThree
    · rw [dihedralLattice_eq_of_three_le (by omega)]
      exact not_exists_sublattice_diamond_of_orderIso (AutCl.dihedralOrderIso n (by omega))

/-- For every positive integer $n \ge 1$, $\mathrm{AutCl}(D_n)$ is a distributive lattice,
constructed from the absence of $N_5$ and $M_3$ sublattices (Corollary 2.8.1). -/
@[instance_reducible]
noncomputable def AutCl.dihedralDistribLattice (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    DistribLattice (AutCl (DihedralGroup n)) :=
  @distribLatticeOfNoPentagonDiamond (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n hn)
    (fun ⟨S, ⟨e⟩⟩ ↦ by
      have h := AutCl.dihedral_not_exists_sublattice_pentagon n hn
      dsimp only at h
      exact h ⟨S, ⟨{
        toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          have hpo := AutCl.dihedralLattice_toPartialOrder n hn
          change _ ↔ @LE.le (AutCl (DihedralGroup n)) AutCl.instPartialOrder.toLE a.1 b.1
          rw [← hpo]
          exact e.map_rel_iff' }⟩⟩)
    (fun ⟨S, ⟨e⟩⟩ ↦ by
      have h := AutCl.dihedral_not_exists_sublattice_diamond n hn
      dsimp only at h
      exact h ⟨S, ⟨{
        toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          have hpo := AutCl.dihedralLattice_toPartialOrder n hn
          change _ ↔ @LE.le (AutCl (DihedralGroup n)) AutCl.instPartialOrder.toLE a.1 b.1
          rw [← hpo]
          exact e.map_rel_iff' }⟩⟩)

/-- For every positive integer $n \ge 1$, $\mathrm{AutCl}(D_n)$ is a modular lattice
(Corollary 2.8.1). -/
theorem AutCl.dihedral_isModularLattice (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    @IsModularLattice (AutCl (DihedralGroup n)) (AutCl.dihedralLattice n hn) := by
  let _ : DistribLattice (AutCl (DihedralGroup n)) := AutCl.dihedralDistribLattice n hn
  exact inferInstance

end DistributivityAndModularity

/-! ### 4. Unconditional Non-Degenerate Witnesses -/

section Witnesses

@[instance_reducible]
private def boundedOrderOfOrderIso {α β : Type*} [PartialOrder α] [Lattice β] [BoundedOrder β]
    (lat : Lattice α) (hlat : lat.toPartialOrder = ‹PartialOrder α›) (e : α ≃o β) :
    @BoundedOrder α lat.toLE :=
  @BoundedOrder.mk α lat.toLE
    (@OrderTop.mk α lat.toLE ⟨e.symm ⊤⟩ fun x ↦ by
      rw [hlat]
      exact e.map_rel_iff.mp (by simp))
    (@OrderBot.mk α lat.toLE ⟨e.symm ⊥⟩ fun x ↦ by
      rw [hlat]
      exact e.map_rel_iff.mp (by simp))

private theorem complementedLatticeOfOrderIso {α β : Type*} [PartialOrder α] [BooleanAlgebra β]
    (lat : Lattice α) (hlat : lat.toPartialOrder = ‹PartialOrder α›) (e : α ≃o β) :
    @ComplementedLattice α lat (boundedOrderOfOrderIso lat hlat e) := by
  let bo := boundedOrderOfOrderIso lat hlat e
  refine @ComplementedLattice.mk α lat bo fun x ↦
    @Exists.intro α (fun y ↦ @IsCompl α lat.toPartialOrder bo x y) (e.symm (e x)ᶜ)
      (@IsCompl.mk α lat.toPartialOrder bo _ _ ?_ ?_)
  · intro c hca hcb
    change @LE.le α lat.toPartialOrder.toLE c x at hca
    change @LE.le α lat.toPartialOrder.toLE c (e.symm (e x)ᶜ) at hcb
    change @LE.le α lat.toPartialOrder.toLE c (e.symm ⊥)
    rw [hlat] at hca hcb ⊢
    rw [← e.map_rel_iff, e.apply_symm_apply]
    exact (le_inf (e.monotone hca)
      ((e.monotone hcb).trans_eq (e.apply_symm_apply _))).trans_eq inf_compl_eq_bot
  · intro c hac hbc
    change @LE.le α lat.toPartialOrder.toLE x c at hac
    change @LE.le α lat.toPartialOrder.toLE (e.symm (e x)ᶜ) c at hbc
    change @LE.le α lat.toPartialOrder.toLE (e.symm ⊤) c
    rw [hlat] at hac hbc ⊢
    rw [← e.map_rel_iff, e.apply_symm_apply]
    exact sup_compl_eq_top.symm.trans_le
      (sup_le (e.monotone hac) ((e.apply_symm_apply _).symm.trans_le (e.monotone hbc)))

/-- Unconditional non-degenerate witness on $D_{12}$: distinct Type (2) subgroups
$\langle r^3, r s \rangle \ne \langle r^3, s \rangle$ collapse to the same automorphic class,
the Type (1) join of divisors $4, 6 \mid 12$ yields the trivial subgroup $\langle r^{12/12}
\rangle$,
and $|\mathrm{AutCl}(D_{2^2})| = 6$. -/
theorem witness_dihedralTwelve :
    dihedralType2Subgroup 12 3 1 ≠ dihedralType2Subgroup 12 3 0 ∧
    AutCl.mk (dihedralType2Subgroup 12 3 1) = AutCl.mk (dihedralType2Subgroup 12 3 0) ∧
    @Max.max (AutCl (DihedralGroup 12)) (AutCl.dihedralLattice 12 (by decide)).toMax
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((12 / 4 : ℕ) : ZMod 12))))
      (AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((12 / 6 : ℕ) : ZMod 12)))) =
      AutCl.mk (Subgroup.zpowers (DihedralGroup.r ((12 / Nat.lcm 4 6 : ℕ) : ZMod 12))) ∧
    Fintype.card (AutCl (DihedralGroup (2 ^ 2))) = 6 := by
  refine ⟨fun heq ↦ ?_, AutCl.mk_dihedralType2Subgroup_eq_zero,
    AutCl.dihedral_sup_type1_type1 (by decide) (by decide) (by decide),
    AutCl.card_dihedralPrimePow Nat.prime_two (by decide)⟩
  have hmem : DihedralGroup.sr (1 : ZMod 12) ∈ dihedralType2Subgroup 12 3 0 := by
    rw [← heq]
    exact Subgroup.subset_closure (by simp)
  rw [dihedralType2Subgroup_eq_dihedralSubgroup (by decide) (by decide)] at hmem
  have hdiv := (DihedralGroup.mem_dihedralSubgroup_sr_iff (by decide)
    (by decide : 12 / 3 ∣ 12) (0 : ZMod 12) (1 : ZMod 12)).mp hmem
  revert hdiv
  decide

/-- Unconditional non-degenerate witness on $D_6 = D_{2 \cdot 3}$:
$\mathrm{AutCl}(D_{2 \cdot 3}) \simeq_o \wp(\{0, 1, 2\})$ has cardinality $8$ and forms a
distributive lattice free of $N_5$ and $M_3$ sublattices. -/
theorem witness_dihedralSix :
    Fintype.card (AutCl (DihedralGroup (2 * 3))) = 8 ∧
    (let _ : Lattice (AutCl (DihedralGroup 6)) := AutCl.dihedralLattice 6 (by decide);
      ¬ ∃ S : Sublattice (AutCl (DihedralGroup 6)), Nonempty (S ≃o PentagonN5)) ∧
    @IsModularLattice (AutCl (DihedralGroup 6)) (AutCl.dihedralLattice 6 (by decide)) := by
  refine ⟨?_, AutCl.dihedral_not_exists_sublattice_pentagon 6 (by decide),
    AutCl.dihedral_isModularLattice 6 (by decide)⟩
  rw [Fintype.card_congr
    (AutCl.dihedralProdPrimesOrderIsoFinset Nat.prime_two Nat.prime_three (by decide)).toEquiv,
    Fintype.card_finset, Fintype.card_fin]
  rfl

/-- Unconditional positive witness for Theorem 2.2 on $D_3$: since
$\mathrm{AutCl}(D_3) \simeq_o \mathrm{Bool} \times \mathrm{Bool}$ is complemented, the subgroup
lattice $L(D_3)$ is complemented via `AutCl.complementedLattice_subgroup_of_complementedLattice`. -/
theorem witness_dihedralThree_complemented :
    Nonempty (ComplementedLattice (Subgroup (DihedralGroup 3))) := by
  let lat := AutCl.dihedralLattice 3 (by decide)
  have hlat := AutCl.dihedralLattice_toPartialOrder 3 (by decide)
  let e := AutCl.dihedralPrimeOrderIsoBoolProd Nat.prime_three (by decide)
  exact ⟨AutCl.complementedLattice_subgroup_of_complementedLattice lat hlat
    (boundedOrderOfOrderIso lat hlat e) (complementedLatticeOfOrderIso lat hlat e)⟩

end Witnesses

end Papers.arxiv_2511_00433

end
