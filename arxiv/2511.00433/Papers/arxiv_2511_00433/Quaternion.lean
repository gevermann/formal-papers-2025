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
public import Papers.arxiv_2511_00433.QuaternionSubgroups
public import Papers.arxiv_2511_00433.QuaternionAutomorphisms

/-!
# Lattice Structure, Meet/Join Formulas, and Distributivity for $\mathrm{AutCl}(Q_{4m})$

This module formalizes the lattice-theoretic results for generalized quaternion (dicyclic)
groups `QuaternionGroup m` ($m \ge 1$) from Ballal and Halder (`arXiv:2511.00433`, Section 2):

1. **Lattice structure and explicit join/meet formulas (Theorem 2.10)**:
   - Explicit `Lattice` structure `AutCl.quaternionLattice` on $\mathrm{AutCl}(Q_{4m})$ for all
     $m \ge 1$, together with $\mathrm{AutCl}(Q_4) \simeq_o C_3$ (`Fin 3`) via
     $Q_4 \cong \mathbb{Z}_4$.
   - Collapse of Type (2) dicyclic classes (`AutCl.mk_quatDicyclicSubgroup_eq_zero`,
     `AutCl.mk_quatDicyclicGenSubgroup_eq_zero`) and explicit join/meet formulas for all cases
     when $m \ge 3$ (including Subcase 2.2 for odd $m$).
2. **$N_5$-freeness, $M_3$-freeness, distributivity, and modularity (Theorems 2.11 & 2.12)**:
   - Absence of $N_5$ and $M_3$ sublattices (`AutCl.quaternion_not_exists_sublattice_pentagon`,
     `AutCl.quaternion_not_exists_sublattice_diamond`), yielding `AutCl.quaternionDistribLattice`
     and `AutCl.quaternion_isModularLattice` for all $m \ge 1$.
3. **Unconditional non-degenerate witness (`witness_quaternionTwelve`)**:
   - Concrete witnesses on $Q_{12}$ and $Q_8$.
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

open PaperLib

/-! ### 1. Lattice Structure and Meet/Join Formulas (Theorem 2.10) -/

section LatticeStructure

/-- Explicit isomorphism $Q_4 \simeq^* \mathbb{Z}_4$. -/
noncomputable def quaternionOneMulEquivZModFour :
    QuaternionGroup 1 ≃* Multiplicative (ZMod 4) :=
  MulEquiv.ofBijective (QuaternionGroup.oddAbelianizationHom (by decide : Odd 1))
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨QuaternionGroup.oddAbelianizationHom_surjective (by decide : Odd 1), by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, QuaternionGroup.nat_card,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩)

/-- Explicit order isomorphism $L(\mathbb{Z}_4) \simeq_o C_3$ (`Fin 3`). -/
noncomputable def subgroupZModFourOrderIsoFinThree :
    Subgroup (Multiplicative (ZMod 4)) ≃o Fin 3 := by
  let G := Multiplicative (ZMod 4)
  have hcardG : Nat.card G = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let g2 : G := Multiplicative.ofAdd 2
  have hg2_ord : orderOf g2 = 2 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm _ ↦ ?_⟩
    interval_cases m
    decide
  let toFin : Subgroup G → Fin 3 := fun H ↦
    if Nat.card H ≤ 1 then 0 else if Nat.card H ≤ 2 then 1 else 2
  let invFin : Fin 3 → Subgroup G
    | 0 => ⊥
    | 1 => Subgroup.zpowers g2
    | 2 => ⊤
  have hinv_card : ∀ i : Fin 3,
      Nat.card (invFin i) = if i = 0 then 1 else if i = 1 then 2 else 4 := by
    intro i
    fin_cases i <;> dsimp [invFin]
    · rw [Subgroup.card_bot]
    · rw [Nat.card_zpowers, hg2_ord]
    · rw [Subgroup.card_top, hcardG]
  have hdvd_four : ∀ H : Subgroup G, Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 := by
    intro H
    have hdvd : Nat.card H ∣ 4 := by
      have h := Subgroup.card_subgroup_dvd_card H
      rwa [hcardG] at h
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hle : Nat.card H ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : Nat.card H <;> simp_all
  have hleft : Function.LeftInverse invFin toFin := by
    intro H
    rcases hdvd_four H with h1 | h2 | h4
    · have hto : toFin H = 0 := by dsimp [toFin]; rw [h1]; norm_num
      rw [hto]; dsimp [invFin]
      exact (Subgroup.card_eq_one.mp h1).symm
    · have hto : toFin H = 1 := by dsimp [toFin]; rw [h2]; norm_num
      rw [hto]; dsimp [invFin]
      exact IsCyclic.subgroup_eq_iff_card_eq.mpr
        ((Nat.card_zpowers g2).trans (hg2_ord.trans h2.symm))
    · have hto : toFin H = 2 := by dsimp [toFin]; rw [h4]; norm_num
      rw [hto]; dsimp [invFin]
      exact (Subgroup.eq_top_of_card_eq H (h4.trans hcardG.symm)).symm
  have hright : Function.RightInverse invFin toFin := fun i ↦ by
    dsimp [toFin]
    rw [hinv_card]
    fin_cases i <;> norm_num
  have hmono_inv : Monotone invFin := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact le_rfl
      | exact bot_le
      | exact le_top
  refine ⟨⟨toFin, invFin, hleft, hright⟩, ?_⟩
  intro H K
  constructor
  · intro hxy
    have hle : invFin (toFin H) ≤ invFin (toFin K) := hmono_inv hxy
    rwa [hleft H, hleft K] at hle
  · intro hxy
    have hcard := Subgroup.card_le_of_le hxy
    dsimp [toFin]
    rcases hdvd_four H with hH | hH | hH <;> rcases hdvd_four K with hK | hK | hK <;>
      rw [hH, hK] at hcard ⊢ <;>
      first | omega | norm_num

/-- Order isomorphism $\mathrm{AutCl}(Q_4) \simeq_o C_3$ (`Fin 3`) via $Q_4 \cong \mathbb{Z}_4$. -/
noncomputable def AutCl.quaternionFourOrderIsoFinThree :
    AutCl (QuaternionGroup 1) ≃o Fin 3 :=
  ((AutCl.orderIsoOfMulEquiv quaternionOneMulEquivZModFour).trans
    (AutCl.zmodOrderIso 4).symm).trans subgroupZModFourOrderIsoFinThree

/-- Explicit `Lattice` structure on $\mathrm{AutCl}(Q_{4m})$ for all $m \ge 1$ extending
`AutCl.instPartialOrder` (Theorem 2.10). -/
@[instance_reducible]
noncomputable def AutCl.quaternionLattice (m : ℕ) [NeZero m] :
    Lattice (AutCl (QuaternionGroup m)) :=
  if h1 : m = 1 then
    h1 ▸ latticeOfOrderIso AutCl.quaternionFourOrderIsoFinThree
  else if h2 : m = 2 then
    h2 ▸ latticeOfOrderIso AutCl.quaternionEightOrderIsoFinFour
  else
    have hm : 3 ≤ m := by
      have := NeZero.pos m
      omega
    latticeOfOrderIso (AutCl.quaternionOrderIso m hm)

/-- The lattice structure `AutCl.quaternionLattice m` extends `AutCl.instPartialOrder`. -/
theorem AutCl.quaternionLattice_toPartialOrder (m : ℕ) [NeZero m] :
    (AutCl.quaternionLattice m).toPartialOrder = AutCl.instPartialOrder := by
  by_cases h1 : m = 1
  · subst h1; unfold AutCl.quaternionLattice; rfl
  · by_cases h2 : m = 2
    · subst h2; unfold AutCl.quaternionLattice; rfl
    · unfold AutCl.quaternionLattice; rw [dite_eq_right h1, dite_eq_right h2]; rfl

/-- Existence of a lattice structure on $\mathrm{AutCl}(Q_{4m})$ for all $m \ge 1$
(Theorem 2.10). -/
theorem AutCl.quaternionNonemptyLattice (m : ℕ) [NeZero m] :
    Nonempty (Lattice (AutCl (QuaternionGroup m))) :=
  ⟨AutCl.quaternionLattice m⟩

/-- For $m \ge 3$, `AutCl.quaternionLattice m` coincides with the lattice induced by
`AutCl.quaternionOrderIso m hm`. -/
theorem quaternionLattice_eq_of_three_le {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    AutCl.quaternionLattice m = latticeOfOrderIso (AutCl.quaternionOrderIso m hm) := by
  unfold AutCl.quaternionLattice
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Every Type (2) dicyclic class $[\langle a^d, xa_i \rangle]$ collapses to
$[\langle a^d, xa_0 \rangle]$. -/
theorem AutCl.mk_quatDicyclicSubgroup_eq_zero (m d i : ℕ) :
    AutCl.mk (quatDicyclicSubgroup m d i) = AutCl.mk (quatDicyclicSubgroup m d 0) :=
  AutCl.mk_eq_mk_iff.mpr (autRel_quatDicyclicSubgroup_zero m d i)

/-- Every generator-form Type (2) class $[\langle x^d, x^i y \rangle]$ collapses to
$[\langle x^d, y \rangle]$. -/
theorem AutCl.mk_quatDicyclicGenSubgroup_eq_zero (m d i : ℕ) :
    AutCl.mk (quatDicyclicGenSubgroup m d i) = AutCl.mk (quatDicyclicGenSubgroup m d 0) :=
  AutCl.mk_eq_mk_iff.mpr (autRel_quatDicyclicGenSubgroup_zero m d i)

private lemma div_dvd_div_of_dvd {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hab : a ∣ b)
    (hb : b ∣ n) : n / b ∣ n / a := by
  rcases hab with ⟨k, rfl⟩
  rcases hb with ⟨q, rfl⟩
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
  refine ⟨k, ?_⟩
  calc a * k * q / a = a * (k * q) / a := by rw [mul_assoc]
    _ = k * q := Nat.mul_div_cancel_left (k * q) ha
    _ = q * k := mul_comm k q
    _ = (a * k * q / (a * k)) * k := by rw [Nat.mul_div_cancel_left q (Nat.mul_pos ha hk)]

private lemma lcm_div_eq_div_gcd {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    Nat.lcm (n / d₁) (n / d₂) = n / Nat.gcd d₁ d₂ := by
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hn
  have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hn
  have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
  have hg_dvd : Nat.gcd d₁ d₂ ∣ n := (Nat.gcd_dvd_left d₁ d₂).trans hd₁
  refine Nat.dvd_antisymm ?_ ?_
  · exact Nat.lcm_dvd (div_dvd_div_of_dvd hn hg_pos (Nat.gcd_dvd_left d₁ d₂) hd₁)
      (div_dvd_div_of_dvd hn hg_pos (Nat.gcd_dvd_right d₁ d₂) hd₂)
  · set L := Nat.lcm (n / d₁) (n / d₂)
    have hLn : L ∣ n := Nat.lcm_dvd (Nat.div_dvd_of_dvd hd₁) (Nat.div_dvd_of_dvd hd₂)
    have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hLn hn
    have hdiv_pos : 0 < n / L := Nat.div_pos (Nat.le_of_dvd hn hLn) hL_pos
    have hdvd1 : n / L ∣ d₁ := by
      have h := div_dvd_div_of_dvd hn (Nat.div_pos (Nat.le_of_dvd hn hd₁) hd₁_pos)
        (Nat.dvd_lcm_left (n / d₁) (n / d₂)) hLn
      rwa [Nat.div_div_self hd₁ hn.ne'] at h
    have hdvd2 : n / L ∣ d₂ := by
      have h := div_dvd_div_of_dvd hn (Nat.div_pos (Nat.le_of_dvd hn hd₂) hd₂_pos)
        (Nat.dvd_lcm_right (n / d₁) (n / d₂)) hLn
      rwa [Nat.div_div_self hd₂ hn.ne'] at h
    have hres := div_dvd_div_of_dvd hn hdiv_pos (Nat.dvd_gcd hdvd1 hdvd2) hg_dvd
    rwa [Nat.div_div_self hLn hn.ne'] at hres

private lemma gcd_div_eq_div_lcm {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    Nat.gcd (n / d₁) (n / d₂) = n / Nat.lcm d₁ d₂ := by
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hn
  have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hn
  have hl_dvd : Nat.lcm d₁ d₂ ∣ n := Nat.lcm_dvd hd₁ hd₂
  refine Nat.dvd_antisymm ?_ ?_
  · set G := Nat.gcd (n / d₁) (n / d₂)
    have hGn : G ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.div_dvd_of_dvd hd₁)
    have hG_pos : 0 < G := Nat.pos_of_dvd_of_pos hGn hn
    have hdvd1 : d₁ ∣ n / G := by
      have h := div_dvd_div_of_dvd hn hG_pos (Nat.gcd_dvd_left (n / d₁) (n / d₂))
        (Nat.div_dvd_of_dvd hd₁)
      rwa [Nat.div_div_self hd₁ hn.ne'] at h
    have hdvd2 : d₂ ∣ n / G := by
      have h := div_dvd_div_of_dvd hn hG_pos (Nat.gcd_dvd_right (n / d₁) (n / d₂))
        (Nat.div_dvd_of_dvd hd₂)
      rwa [Nat.div_div_self hd₂ hn.ne'] at h
    have hres := div_dvd_div_of_dvd hn
      (Nat.pos_of_dvd_of_pos hl_dvd hn) (Nat.lcm_dvd hdvd1 hdvd2) (Nat.div_dvd_of_dvd hGn)
    rwa [Nat.div_div_self hGn hn.ne'] at hres
  · exact Nat.dvd_gcd (div_dvd_div_of_dvd hn hd₁_pos (Nat.dvd_lcm_left d₁ d₂) hl_dvd)
      (div_dvd_div_of_dvd hn hd₂_pos (Nat.dvd_lcm_right d₁ d₂) hl_dvd)

private lemma quatOrderIso_mk_cyclic {m d : ℕ} [NeZero m] (hm : 3 ≤ m) (hd : d ∣ 2 * m) :
    (AutCl.quaternionOrderIso m hm (AutCl.mk (quatCyclicSubgroup m d))).div.1 = (2 * m) / d ∧
    (AutCl.quaternionOrderIso m hm (AutCl.mk (quatCyclicSubgroup m d))).isDicyclic = false := by
  have hm_pos : 0 < 2 * m := by have := NeZero.pos m; omega
  let p : QuatAutClSublattice m :=
    { div := ⟨(2 * m) / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hm_pos.ne'⟩⟩
      isDicyclic := false
      even_of_isDicyclic := fun h ↦ by cases h }
  have hp : (AutCl.quaternionOrderIso m hm).symm p = AutCl.mk (quatCyclicSubgroup m d) :=
    congrArg (fun k ↦ AutCl.mk (quatCyclicSubgroup m k)) (Nat.div_div_self hd hm_pos.ne')
  rw [← hp, (AutCl.quaternionOrderIso m hm).apply_symm_apply]
  exact ⟨rfl, rfl⟩

private lemma quatOrderIso_mk_dicyclic {m d : ℕ} [NeZero m] (hm : 3 ≤ m) (hd : d ∣ m) :
    (AutCl.quaternionOrderIso m hm (AutCl.mk (quatDicyclicGenSubgroup m d 0))).div.1 =
      (2 * m) / d ∧
    (AutCl.quaternionOrderIso m hm
      (AutCl.mk (quatDicyclicGenSubgroup m d 0))).isDicyclic = true := by
  have hm_pos : 0 < 2 * m := by have := NeZero.pos m; omega
  have hd2 : d ∣ 2 * m := dvd_mul_of_dvd_right hd 2
  let p : QuatAutClSublattice m :=
    { div := ⟨(2 * m) / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd2, hm_pos.ne'⟩⟩
      isDicyclic := true
      even_of_isDicyclic := fun _ ↦ ⟨m / d, by rw [← two_mul]; exact Nat.mul_div_assoc 2 hd⟩ }
  have hp : (AutCl.quaternionOrderIso m hm).symm p =
      AutCl.mk (quatDicyclicGenSubgroup m d 0) :=
    (congrArg (fun k ↦ AutCl.mk (quatDicyclicSubgroup m k 0))
      (Nat.div_div_self hd2 hm_pos.ne')).trans
      (congrArg AutCl.mk (quatDicyclicGenSubgroup_zero m d).symm)
  rw [← hp, (AutCl.quaternionOrderIso m hm).apply_symm_apply]
  exact ⟨rfl, rfl⟩

/-- Explicit join of two Type (1) cyclic classes in $\mathrm{AutCl}(Q_{4m})$ ($m \ge 3$,
Theorem 2.10 Case 1):
$[\langle a^{d_1} \rangle] \vee' [\langle a^{d_2} \rangle] = [\langle a^{\gcd(d_1, d_2)} \rangle]$.
-/
theorem AutCl.quaternion_sup_cyclic_cyclic {m d₁ d₂ : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hd₁ : d₁ ∣ 2 * m) (hd₂ : d₂ ∣ 2 * m) :
    @Max.max (AutCl (QuaternionGroup m)) (AutCl.quaternionLattice m).toMax
      (AutCl.mk (quatCyclicSubgroup m d₁))
      (AutCl.mk (quatCyclicSubgroup m d₂)) =
    AutCl.mk (quatCyclicSubgroup m (Nat.gcd d₁ d₂)) := by
  rw [quaternionLattice_eq_of_three_le hm]
  let e := AutCl.quaternionOrderIso m hm
  apply e.injective
  change e (e.symm (e _ ⊔ e _)) = _
  rw [e.apply_symm_apply]
  have h1 := quatOrderIso_mk_cyclic hm hd₁
  have h2 := quatOrderIso_mk_cyclic hm hd₂
  have h3 := quatOrderIso_mk_cyclic hm ((Nat.gcd_dvd_left d₁ d₂).trans hd₁)
  refine QuatAutClSublattice.ext (Order.DivisorLattice.ext ?_) ?_
  · change ((e _).div ⊔ (e _).div).1 = (e _).div.1
    rw [Order.DivisorLattice.sup_val, h1.1, h2.1, h3.1]
    exact lcm_div_eq_div_gcd (by omega) hd₁ hd₂
  · change ((e _).isDicyclic || (e _).isDicyclic) = (e _).isDicyclic
    rw [h1.2, h2.2, h3.2]; rfl

/-- Explicit meet of two Type (1) cyclic classes in $\mathrm{AutCl}(Q_{4m})$ ($m \ge 3$,
Theorem 2.10 Case 1):
$[\langle a^{d_1} \rangle] \wedge' [\langle a^{d_2} \rangle] =
[\langle a^{\mathrm{lcm}(d_1, d_2)} \rangle]$. -/
theorem AutCl.quaternion_inf_cyclic_cyclic {m d₁ d₂ : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hd₁ : d₁ ∣ 2 * m) (hd₂ : d₂ ∣ 2 * m) :
    @Min.min (AutCl (QuaternionGroup m)) (AutCl.quaternionLattice m).toMin
      (AutCl.mk (quatCyclicSubgroup m d₁))
      (AutCl.mk (quatCyclicSubgroup m d₂)) =
    AutCl.mk (quatCyclicSubgroup m (Nat.lcm d₁ d₂)) := by
  rw [quaternionLattice_eq_of_three_le hm]
  let e := AutCl.quaternionOrderIso m hm
  apply e.injective
  change e (e.symm (e _ ⊓ e _)) = _
  rw [e.apply_symm_apply]
  have h1 := quatOrderIso_mk_cyclic hm hd₁
  have h2 := quatOrderIso_mk_cyclic hm hd₂
  have h3 := quatOrderIso_mk_cyclic hm (Nat.lcm_dvd hd₁ hd₂)
  refine QuatAutClSublattice.ext (Order.DivisorLattice.ext ?_) ?_
  · change ((e _).div ⊓ (e _).div).1 = (e _).div.1
    rw [Order.DivisorLattice.inf_val, h1.1, h2.1, h3.1]
    exact gcd_div_eq_div_lcm (by omega) hd₁ hd₂
  · change ((e _).isDicyclic && (e _).isDicyclic) = (e _).isDicyclic
    rw [h1.2, h2.2, h3.2]; rfl

/-- Explicit join of a Type (1) cyclic class and a Type (2) dicyclic class in
$\mathrm{AutCl}(Q_{4m})$ ($m \ge 3$, Theorem 2.10 Case 2):
$[\langle a^{d_1} \rangle] \vee' [\langle x^{d_2}, x^i y \rangle] =
[\langle x^{\gcd(d_1, d_2)}, y \rangle]$. -/
theorem AutCl.quaternion_sup_cyclic_dicyclic {m d₁ d₂ : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hd₁ : d₁ ∣ 2 * m) (hd₂ : d₂ ∣ m) (i : ℕ) :
    @Max.max (AutCl (QuaternionGroup m)) (AutCl.quaternionLattice m).toMax
      (AutCl.mk (quatCyclicSubgroup m d₁))
      (AutCl.mk (quatDicyclicGenSubgroup m d₂ i)) =
    AutCl.mk (quatDicyclicGenSubgroup m (Nat.gcd d₁ d₂) 0) := by
  rw [AutCl.mk_quatDicyclicGenSubgroup_eq_zero m d₂ i, quaternionLattice_eq_of_three_le hm]
  let e := AutCl.quaternionOrderIso m hm
  apply e.injective
  change e (e.symm (e _ ⊔ e _)) = _
  rw [e.apply_symm_apply]
  have h1 := quatOrderIso_mk_cyclic hm hd₁
  have h2 := quatOrderIso_mk_dicyclic hm hd₂
  have h3 := quatOrderIso_mk_dicyclic hm ((Nat.gcd_dvd_right d₁ d₂).trans hd₂)
  refine QuatAutClSublattice.ext (Order.DivisorLattice.ext ?_) ?_
  · change ((e _).div ⊔ (e _).div).1 = (e _).div.1
    rw [Order.DivisorLattice.sup_val, h1.1, h2.1, h3.1]
    exact lcm_div_eq_div_gcd (by omega) hd₁ (dvd_mul_of_dvd_right hd₂ 2)
  · change ((e _).isDicyclic || (e _).isDicyclic) = (e _).isDicyclic
    rw [h1.2, h2.2, h3.2]; rfl

/-- Explicit meet of a Type (1) cyclic class and a Type (2) dicyclic class in
$\mathrm{AutCl}(Q_{4m})$ ($m \ge 3$, Theorem 2.10 Case 2):
$[\langle a^{d_1} \rangle] \wedge' [\langle x^{d_2}, x^i y \rangle] =
[\langle a^{\mathrm{lcm}(d_1, d_2)} \rangle]$. -/
theorem AutCl.quaternion_inf_cyclic_dicyclic {m d₁ d₂ : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hd₁ : d₁ ∣ 2 * m) (hd₂ : d₂ ∣ m) (i : ℕ) :
    @Min.min (AutCl (QuaternionGroup m)) (AutCl.quaternionLattice m).toMin
      (AutCl.mk (quatCyclicSubgroup m d₁))
      (AutCl.mk (quatDicyclicGenSubgroup m d₂ i)) =
    AutCl.mk (quatCyclicSubgroup m (Nat.lcm d₁ d₂)) := by
  rw [AutCl.mk_quatDicyclicGenSubgroup_eq_zero m d₂ i, quaternionLattice_eq_of_three_le hm]
  let e := AutCl.quaternionOrderIso m hm
  apply e.injective
  change e (e.symm (e _ ⊓ e _)) = _
  rw [e.apply_symm_apply]
  have h1 := quatOrderIso_mk_cyclic hm hd₁
  have h2 := quatOrderIso_mk_dicyclic hm hd₂
  have h3 := quatOrderIso_mk_cyclic hm (Nat.lcm_dvd hd₁ (dvd_mul_of_dvd_right hd₂ 2))
  refine QuatAutClSublattice.ext (Order.DivisorLattice.ext ?_) ?_
  · change ((e _).div ⊓ (e _).div).1 = (e _).div.1
    rw [Order.DivisorLattice.inf_val, h1.1, h2.1, h3.1]
    exact gcd_div_eq_div_lcm (by omega) hd₁ (dvd_mul_of_dvd_right hd₂ 2)
  · change ((e _).isDicyclic && (e _).isDicyclic) = (e _).isDicyclic
    rw [h1.2, h2.2, h3.2]; rfl

/-- Explicit meet in Theorem 2.10 Subcase 2.2 when $m$ is odd, $d_1' \mid m$, and $d_2 \mid m$:
$[\langle a^{2 d_1'} \rangle] \wedge' [\langle x^{d_2}, x^i y \rangle] =
[\langle a^{2 \mathrm{lcm}(d_1', d_2)} \rangle]$. -/
theorem AutCl.quaternion_inf_cyclic_dicyclic_odd_even {m d₁' d₂ : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hm_odd : Odd m) (hd₁' : d₁' ∣ m) (hd₂ : d₂ ∣ m) (i : ℕ) :
    @Min.min (AutCl (QuaternionGroup m)) (AutCl.quaternionLattice m).toMin
      (AutCl.mk (quatCyclicSubgroup m (2 * d₁')))
      (AutCl.mk (quatDicyclicGenSubgroup m d₂ i)) =
    AutCl.mk (quatCyclicSubgroup m (2 * Nat.lcm d₁' d₂)) := by
  have hinf := AutCl.quaternion_inf_cyclic_dicyclic hm (Nat.mul_dvd_mul_left 2 hd₁') hd₂ i
  have hlcm : Nat.lcm (2 * d₁') d₂ = 2 * Nat.lcm d₁' d₂ := by
    refine Nat.dvd_antisymm ?_ ?_
    · exact Nat.lcm_dvd (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_left d₁' d₂))
        (dvd_mul_of_dvd_right (Nat.dvd_lcm_right d₁' d₂) 2)
    · have h2 : 2 ∣ Nat.lcm (2 * d₁') d₂ :=
        (dvd_mul_right 2 d₁').trans (Nat.dvd_lcm_left (2 * d₁') d₂)
      have hl : Nat.lcm d₁' d₂ ∣ Nat.lcm (2 * d₁') d₂ :=
        Nat.lcm_dvd ((dvd_mul_left d₁' 2).trans (Nat.dvd_lcm_left _ _))
          (Nat.dvd_lcm_right _ _)
      have hcopL : Nat.Coprime 2 (Nat.lcm d₁' d₂) := by
        refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h2l ↦ ?_
        have hlm : Nat.lcm d₁' d₂ ∣ m := Nat.lcm_dvd hd₁' hd₂
        exact Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr (h2l.trans hlm))
      exact hcopL.mul_dvd_of_dvd_of_dvd h2 hl
  rwa [hlcm] at hinf

/-- Explicit join of two Type (2) dicyclic classes in $\mathrm{AutCl}(Q_{4m})$ ($m \ge 3$,
Theorem 2.10 Case 3):
$[\langle x^{d_1}, x^{i_1} y \rangle] \vee' [\langle x^{d_2}, x^{i_2} y \rangle] =
[\langle x^{\gcd(d_1, d_2)}, y \rangle]$. -/
theorem AutCl.quaternion_sup_dicyclic_dicyclic {m d₁ d₂ : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hd₁ : d₁ ∣ m) (hd₂ : d₂ ∣ m) (i₁ i₂ : ℕ) :
    @Max.max (AutCl (QuaternionGroup m)) (AutCl.quaternionLattice m).toMax
      (AutCl.mk (quatDicyclicGenSubgroup m d₁ i₁))
      (AutCl.mk (quatDicyclicGenSubgroup m d₂ i₂)) =
    AutCl.mk (quatDicyclicGenSubgroup m (Nat.gcd d₁ d₂) 0) := by
  rw [AutCl.mk_quatDicyclicGenSubgroup_eq_zero m d₁ i₁,
    AutCl.mk_quatDicyclicGenSubgroup_eq_zero m d₂ i₂, quaternionLattice_eq_of_three_le hm]
  let e := AutCl.quaternionOrderIso m hm
  apply e.injective
  change e (e.symm (e _ ⊔ e _)) = _
  rw [e.apply_symm_apply]
  have h1 := quatOrderIso_mk_dicyclic hm hd₁
  have h2 := quatOrderIso_mk_dicyclic hm hd₂
  have h3 := quatOrderIso_mk_dicyclic hm ((Nat.gcd_dvd_left d₁ d₂).trans hd₁)
  refine QuatAutClSublattice.ext (Order.DivisorLattice.ext ?_) ?_
  · change ((e _).div ⊔ (e _).div).1 = (e _).div.1
    rw [Order.DivisorLattice.sup_val, h1.1, h2.1, h3.1]
    exact lcm_div_eq_div_gcd (by omega) (dvd_mul_of_dvd_right hd₁ 2) (dvd_mul_of_dvd_right hd₂ 2)
  · change ((e _).isDicyclic || (e _).isDicyclic) = (e _).isDicyclic
    rw [h1.2, h2.2, h3.2]; rfl

/-- Explicit meet of two Type (2) dicyclic classes in $\mathrm{AutCl}(Q_{4m})$ ($m \ge 3$,
Theorem 2.10 Case 3):
$[\langle x^{d_1}, x^{i_1} y \rangle] \wedge' [\langle x^{d_2}, x^{i_2} y \rangle] =
[\langle x^{\mathrm{lcm}(d_1, d_2)}, y \rangle]$. -/
theorem AutCl.quaternion_inf_dicyclic_dicyclic {m d₁ d₂ : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hd₁ : d₁ ∣ m) (hd₂ : d₂ ∣ m) (i₁ i₂ : ℕ) :
    @Min.min (AutCl (QuaternionGroup m)) (AutCl.quaternionLattice m).toMin
      (AutCl.mk (quatDicyclicGenSubgroup m d₁ i₁))
      (AutCl.mk (quatDicyclicGenSubgroup m d₂ i₂)) =
    AutCl.mk (quatDicyclicGenSubgroup m (Nat.lcm d₁ d₂) 0) := by
  rw [AutCl.mk_quatDicyclicGenSubgroup_eq_zero m d₁ i₁,
    AutCl.mk_quatDicyclicGenSubgroup_eq_zero m d₂ i₂, quaternionLattice_eq_of_three_le hm]
  let e := AutCl.quaternionOrderIso m hm
  apply e.injective
  change e (e.symm (e _ ⊓ e _)) = _
  rw [e.apply_symm_apply]
  have h1 := quatOrderIso_mk_dicyclic hm hd₁
  have h2 := quatOrderIso_mk_dicyclic hm hd₂
  have h3 := quatOrderIso_mk_dicyclic hm (Nat.lcm_dvd hd₁ hd₂)
  refine QuatAutClSublattice.ext (Order.DivisorLattice.ext ?_) ?_
  · change ((e _).div ⊓ (e _).div).1 = (e _).div.1
    rw [Order.DivisorLattice.inf_val, h1.1, h2.1, h3.1]
    exact gcd_div_eq_div_lcm (by omega) (dvd_mul_of_dvd_right hd₁ 2) (dvd_mul_of_dvd_right hd₂ 2)
  · change ((e _).isDicyclic && (e _).isDicyclic) = (e _).isDicyclic
    rw [h1.2, h2.2, h3.2]; rfl

end LatticeStructure

/-! ### 2. $N_5$-Freeness, $M_3$-Freeness, Distributivity, and Modularity (Theorems 2.11–2.12) -/

section DistributivityAndModularity

/-- For every positive integer $m \ge 1$, the lattice $\mathrm{AutCl}(Q_{4m})$ contains no
sublattice isomorphic to the pentagon $N_5$ (Theorem 2.11). -/
theorem AutCl.quaternion_not_exists_sublattice_pentagon (m : ℕ) [NeZero m] :
    let _ : Lattice (AutCl (QuaternionGroup m)) := AutCl.quaternionLattice m
    ¬ ∃ S : Sublattice (AutCl (QuaternionGroup m)), Nonempty (S ≃o PentagonN5) := by
  by_cases h1 : m = 1
  · subst h1
    exact not_exists_sublattice_pentagon_of_orderIso AutCl.quaternionFourOrderIsoFinThree
  · by_cases h2 : m = 2
    · subst h2
      exact not_exists_sublattice_pentagon_of_orderIso AutCl.quaternionEightOrderIsoFinFour
    · have hm : 3 ≤ m := by have := NeZero.pos m; omega
      rw [quaternionLattice_eq_of_three_le hm]
      exact not_exists_sublattice_pentagon_of_orderIso (AutCl.quaternionOrderIso m hm)

/-- For every positive integer $m \ge 1$, the lattice $\mathrm{AutCl}(Q_{4m})$ contains no
sublattice isomorphic to the diamond $M_3$ (Theorem 2.12). -/
theorem AutCl.quaternion_not_exists_sublattice_diamond (m : ℕ) [NeZero m] :
    let _ : Lattice (AutCl (QuaternionGroup m)) := AutCl.quaternionLattice m
    ¬ ∃ S : Sublattice (AutCl (QuaternionGroup m)), Nonempty (S ≃o ModularM (Fin 3)) := by
  by_cases h1 : m = 1
  · subst h1
    exact not_exists_sublattice_diamond_of_orderIso AutCl.quaternionFourOrderIsoFinThree
  · by_cases h2 : m = 2
    · subst h2
      exact not_exists_sublattice_diamond_of_orderIso AutCl.quaternionEightOrderIsoFinFour
    · have hm : 3 ≤ m := by have := NeZero.pos m; omega
      rw [quaternionLattice_eq_of_three_le hm]
      exact not_exists_sublattice_diamond_of_orderIso (AutCl.quaternionOrderIso m hm)

/-- For every positive integer $m \ge 1$, $\mathrm{AutCl}(Q_{4m})$ is a distributive lattice,
constructed from the absence of $N_5$ and $M_3$ sublattices. -/
@[instance_reducible]
noncomputable def AutCl.quaternionDistribLattice (m : ℕ) [NeZero m] :
    DistribLattice (AutCl (QuaternionGroup m)) :=
  @distribLatticeOfNoPentagonDiamond (AutCl (QuaternionGroup m)) (AutCl.quaternionLattice m)
    (by
      rintro ⟨S, ⟨e⟩⟩
      refine AutCl.quaternion_not_exists_sublattice_pentagon m
        ⟨S, ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {a b} ↦ e.map_rel_iff'.trans ?_ }⟩⟩
      change @LE.le _
        (AutCl.quaternionLattice m).toSemilatticeInf.toPartialOrder.toPreorder.toLE a.1 b.1 ↔
        a.1 ≤ b.1
      have h' : (AutCl.quaternionLattice m).toSemilatticeInf.toPartialOrder =
          AutCl.instPartialOrder := AutCl.quaternionLattice_toPartialOrder m
      rw [h'])
    (by
      rintro ⟨S, ⟨e⟩⟩
      refine AutCl.quaternion_not_exists_sublattice_diamond m
        ⟨S, ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {a b} ↦ e.map_rel_iff'.trans ?_ }⟩⟩
      change @LE.le _
        (AutCl.quaternionLattice m).toSemilatticeInf.toPartialOrder.toPreorder.toLE a.1 b.1 ↔
        a.1 ≤ b.1
      have h' : (AutCl.quaternionLattice m).toSemilatticeInf.toPartialOrder =
          AutCl.instPartialOrder := AutCl.quaternionLattice_toPartialOrder m
      rw [h'])

/-- For every positive integer $m \ge 1$, $\mathrm{AutCl}(Q_{4m})$ is a modular lattice. -/
theorem AutCl.quaternion_isModularLattice (m : ℕ) [NeZero m] :
    @IsModularLattice (AutCl (QuaternionGroup m)) (AutCl.quaternionLattice m) := by
  let _ : DistribLattice (AutCl (QuaternionGroup m)) := AutCl.quaternionDistribLattice m
  exact inferInstance

end DistributivityAndModularity

/-! ### 3. Unconditional Non-Degenerate Witness -/

section Witnesses

/-- Unconditional non-degenerate witness on $Q_{12}$ and $Q_8$: distinct Type (2) subgroups
$\langle x^3, x y \rangle \ne \langle x^3, y \rangle$ in $Q_{12}$ collapse to the same
automorphic class, explicit join and meet formulas hold on $Q_{12}$ (including Subcase 2.2 for
odd $m = 3$), and both $\mathrm{AutCl}(Q_{12})$ and $\mathrm{AutCl}(Q_8)$ are $N_5$-free
modular lattices. -/
theorem witness_quaternionTwelve :
    quatDicyclicGenSubgroup 3 3 1 ≠ quatDicyclicGenSubgroup 3 3 0 ∧
    AutCl.mk (quatDicyclicGenSubgroup 3 3 1) = AutCl.mk (quatDicyclicGenSubgroup 3 3 0) ∧
    @Max.max (AutCl (QuaternionGroup 3)) (AutCl.quaternionLattice 3).toMax
      (AutCl.mk (quatCyclicSubgroup 3 2))
      (AutCl.mk (quatDicyclicGenSubgroup 3 3 1)) =
      AutCl.mk (quatDicyclicGenSubgroup 3 1 0) ∧
    @Min.min (AutCl (QuaternionGroup 3)) (AutCl.quaternionLattice 3).toMin
      (AutCl.mk (quatCyclicSubgroup 3 2))
      (AutCl.mk (quatDicyclicGenSubgroup 3 3 1)) =
      AutCl.mk (quatCyclicSubgroup 3 6) ∧
    (let _ : Lattice (AutCl (QuaternionGroup 3)) := AutCl.quaternionLattice 3;
      ¬ ∃ S : Sublattice (AutCl (QuaternionGroup 3)), Nonempty (S ≃o PentagonN5)) ∧
    @IsModularLattice (AutCl (QuaternionGroup 3)) (AutCl.quaternionLattice 3) ∧
    (let _ : Lattice (AutCl (QuaternionGroup 2)) := AutCl.quaternionLattice 2;
      ¬ ∃ S : Sublattice (AutCl (QuaternionGroup 2)), Nonempty (S ≃o PentagonN5)) ∧
    @IsModularLattice (AutCl (QuaternionGroup 2)) (AutCl.quaternionLattice 2) := by
  refine ⟨fun heq ↦ ?_, AutCl.mk_quatDicyclicGenSubgroup_eq_zero 3 3 1,
    AutCl.quaternion_sup_cyclic_dicyclic (by decide) (by decide) (by decide) 1,
    AutCl.quaternion_inf_cyclic_dicyclic_odd_even (m := 3) (d₁' := 1) (d₂ := 3)
      (by decide) (by decide) (by decide) (by decide) 1,
    AutCl.quaternion_not_exists_sublattice_pentagon 3,
    AutCl.quaternion_isModularLattice 3,
    AutCl.quaternion_not_exists_sublattice_pentagon 2,
    AutCl.quaternion_isModularLattice 2⟩
  have hmem : QuaternionGroup.xa (2 : ZMod (2 * 3)) ∈ quatDicyclicGenSubgroup 3 3 0 := by
    rw [← heq, quatDicyclicGenSubgroup_eq_sub (by decide : 1 ≤ 3)]
    exact Subgroup.subset_closure (by simp)
  rw [quatDicyclicGenSubgroup_zero] at hmem
  have hcast := (mem_quatDicyclicSubgroup_xa_iff (by decide) (by decide) 0
    (2 : ZMod (2 * 3))).mp hmem
  rw [map_natCast, map_ofNat] at hcast
  revert hcast
  decide

end Witnesses

end Papers.arxiv_2511_00433

end
