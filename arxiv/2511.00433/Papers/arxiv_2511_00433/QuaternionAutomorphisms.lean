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

public import Papers.arxiv_2511_00433.Defs
public import Papers.arxiv_2511_00433.QuaternionSubgroups
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Automorphism Group and Poset Isomorphism for $Q_{4m}$ ($m \ge 3$)

Formalizes the automorphism group $\mathrm{Aut}(Q_{4m})$ (Theorem 2.9) and the automorphic
subgroup poset isomorphism $\mathrm{AutCl}(Q_{4m}) \simeq_o \mathrm{QuatAutClSublattice}\ m$
(Theorem 2.10) for `QuaternionGroup m` (`arXiv:2511.00433`, Section 2).
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

open PaperLib
open QuaternionGroup (a xa)
open TauCeti (quaternionRotations)

/-! ### 1. Automorphism Group of $Q_{4m}$ for $m \ge 3$ (Section 2, Theorem 2.9) -/

/-- For $3 \le m$, `TauCeti.quaternionRotations m` is characteristic in `QuaternionGroup m`. -/
theorem quatCharacteristicRotations {m : ℕ} (hm : 3 ≤ m) :
    (quaternionRotations m).Characteristic := by
  have : NeZero m := ⟨by omega⟩
  have hmem (φ : MulAut (QuaternionGroup m)) (g : QuaternionGroup m)
      (hg : g ∈ quaternionRotations m) : φ g ∈ quaternionRotations m := by
    obtain ⟨i, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp hg
    have ha1 : φ (a 1) ∈ quaternionRotations m := by
      rcases hφ : φ (a 1) with r | k
      · exact TauCeti.a_mem_quaternionRotations r
      · have hord := MulEquiv.orderOf_eq φ (a (1 : ZMod (2 * m)))
        rw [hφ, QuaternionGroup.orderOf_xa, QuaternionGroup.orderOf_a_one] at hord; omega
    rw [show a i = (a (1 : ZMod (2 * m))) ^ (ZMod.cast i : ℤ) by
      rw [quat_a_zpow, one_mul, ZMod.intCast_zmod_cast], map_zpow]
    exact zpow_mem ha1 _
  exact ⟨fun φ ↦ by ext x; exact ⟨fun hx ↦ by simpa using hmem φ⁻¹ (φ x) hx, hmem φ x⟩⟩

private lemma unit_mul_natCast_m_eq {m : ℕ} (u : (ZMod (2 * m))ˣ) :
    (u : ZMod (2 * m)) * (m : ZMod (2 * m)) = (m : ZMod (2 * m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : NeZero (2 * m) := ⟨by omega⟩
    have hnot2 : ¬ 2 ∣ (u : ZMod (2 * m)).val := fun h2 ↦ Nat.Prime.not_dvd_one Nat.prime_two
      ((ZMod.val_coe_unit_coprime u) ▸ Nat.dvd_gcd h2 (dvd_mul_right 2 m))
    have hodd : (u : ZMod (2 * m)).val = 2 * ((u : ZMod (2 * m)).val / 2) + 1 := by omega
    have hmul_eq : (u : ZMod (2 * m)).val * m =
        (2 * m) * ((u : ZMod (2 * m)).val / 2) + m :=
      calc (u : ZMod (2 * m)).val * m
        _ = (2 * ((u : ZMod (2 * m)).val / 2) + 1) * m := congrArg (· * m) hodd
        _ = (2 * m) * ((u : ZMod (2 * m)).val / 2) + m := by ring
    rw [← ZMod.natCast_zmod_val (u : ZMod (2 * m)), ← Nat.cast_mul, hmul_eq,
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

/-- Underlying endomorphism function of `quatAutOfAffine m g`. -/
def quatAffineEndFun (m : ℕ) (g : TauCeti.AffineGroup (ZMod (2 * m))) :
    QuaternionGroup m → QuaternionGroup m
  | a i => a ((g.right : ZMod (2 * m)) * i)
  | xa i => xa ((g.right : ZMod (2 * m)) * i + g.left.toAdd)

/-- Composition law for `quatAffineEndFun m`. -/
theorem quatAffineEndFun_comp (m : ℕ) (g h : TauCeti.AffineGroup (ZMod (2 * m)))
    (x : QuaternionGroup m) :
    quatAffineEndFun m g (quatAffineEndFun m h x) = quatAffineEndFun m (g * h) x := by
  rcases x with i | i
  · simp only [quatAffineEndFun, SemidirectProduct.mul_right, Units.val_mul, mul_assoc]
  · simp only [quatAffineEndFun, SemidirectProduct.mul_right, Units.val_mul,
      SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd,
      QuaternionGroup.xa.injEq]; ring

/-- For $g = (b, u) \in \mathrm{AffineGroup}(\mathbb{Z}/2m\mathbb{Z})$, the automorphism of
`QuaternionGroup m` sending $a_i \mapsto a_{ui}$ and $xa_i \mapsto xa_{ui + b}$. -/
def quatAutOfAffine (m : ℕ) (g : TauCeti.AffineGroup (ZMod (2 * m))) :
    MulAut (QuaternionGroup m) where
  toFun := quatAffineEndFun m g
  invFun := quatAffineEndFun m g⁻¹
  left_inv x := (quatAffineEndFun_comp m g⁻¹ g x).trans
    (by rw [inv_mul_cancel]; rcases x with i | i <;> simp [quatAffineEndFun])
  right_inv x := (quatAffineEndFun_comp m g g⁻¹ x).trans
    (by rw [mul_inv_cancel]; rcases x with i | i <;> simp [quatAffineEndFun])
  map_mul' x y := by
    have hum := unit_mul_natCast_m_eq g.right
    rcases x with i | i <;> rcases y with j | j
    · simp only [quatAffineEndFun, QuaternionGroup.a_mul_a, QuaternionGroup.a.injEq]; ring
    · simp only [quatAffineEndFun, QuaternionGroup.a_mul_xa, QuaternionGroup.xa.injEq]; ring
    · simp only [quatAffineEndFun, QuaternionGroup.xa_mul_a, QuaternionGroup.xa.injEq]; ring
    · simp only [quatAffineEndFun, QuaternionGroup.xa_mul_xa, QuaternionGroup.a.injEq]
      rw [mul_sub, mul_add, hum]; ring

/-- Evaluation of `quatAutOfAffine` on a rotation `a i`. -/
@[simp, grind =] theorem quatAutOfAffine_a (m : ℕ) (g : TauCeti.AffineGroup (ZMod (2 * m)))
    (i : ZMod (2 * m)) : quatAutOfAffine m g (a i) = a ((g.right : ZMod (2 * m)) * i) := rfl

/-- Evaluation of `quatAutOfAffine` on a non-rotation `xa i`. -/
@[simp, grind =] theorem quatAutOfAffine_xa (m : ℕ) (g : TauCeti.AffineGroup (ZMod (2 * m)))
    (i : ZMod (2 * m)) :
    quatAutOfAffine m g (xa i) = xa ((g.right : ZMod (2 * m)) * i + g.left.toAdd) := rfl

/-- Group homomorphism `TauCeti.AffineGroup (ZMod (2 * m)) →* MulAut (QuaternionGroup m)`. -/
def quatAffineToMulAut (m : ℕ) :
    TauCeti.AffineGroup (ZMod (2 * m)) →* MulAut (QuaternionGroup m) where
  toFun := quatAutOfAffine m
  map_one' := MulEquiv.ext fun x ↦ by rcases x with i | i <;> simp [quatAutOfAffine,
    quatAffineEndFun]
  map_mul' g h := MulEquiv.ext fun x ↦ (quatAffineEndFun_comp m g h x).symm

/-- Unfolding equation for `quatAffineToMulAut`. -/
@[simp, grind =] theorem quatAffineToMulAut_apply (m : ℕ)
    (g : TauCeti.AffineGroup (ZMod (2 * m))) : quatAffineToMulAut m g = quatAutOfAffine m g := rfl

/-- **Automorphism group of $Q_{4m}$**: for $3 \le m$,
`TauCeti.AffineGroup (ZMod (2 * m)) ≃* MulAut (QuaternionGroup m)`. -/
noncomputable def quatAffineMulEquivMulAut {m : ℕ} (hm : 3 ≤ m) :
    TauCeti.AffineGroup (ZMod (2 * m)) ≃* MulAut (QuaternionGroup m) := by
  refine MulEquiv.ofBijective (quatAffineToMulAut m) ⟨?_, fun φ ↦ ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg; rw [MonoidHom.mem_ker] at hg
    have hxa0 := DFunLike.congr_fun hg (xa 0); have ha1 := DFunLike.congr_fun hg (a 1)
    simp only [quatAffineToMulAut_apply, quatAutOfAffine_xa, quatAutOfAffine_a, mul_zero,
      zero_add, mul_one, MulAut.one_apply, QuaternionGroup.xa.injEq,
      QuaternionGroup.a.injEq] at hxa0 ha1
    exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (Multiplicative.ext hxa0) (Units.ext ha1))
  · have hchar := quatCharacteristicRotations hm
    obtain ⟨v, hv⟩ := TauCeti.mem_quaternionRotations_iff.mp
      ((SetLike.ext_iff.mp (hchar.fixed φ) (a 1)).mpr (TauCeti.a_mem_quaternionRotations 1))
    change φ (a 1) = a v at hv
    obtain ⟨w, hw⟩ := TauCeti.mem_quaternionRotations_iff.mp
      ((SetLike.ext_iff.mp (hchar.fixed φ⁻¹) (a 1)).mpr (TauCeti.a_mem_quaternionRotations 1))
    change φ⁻¹ (a 1) = a w at hw
    have hφ_a (t : ZMod (2 * m)) : φ (a t) = a (v * t) := by
      rw [show a t = (a (1 : ZMod (2 * m))) ^ (ZMod.cast t : ℤ) by
        rw [quat_a_zpow, one_mul, ZMod.intCast_zmod_cast], map_zpow, hv, quat_a_zpow,
        ZMod.intCast_zmod_cast]
    have hvw : v * w = 1 :=
      QuaternionGroup.a.inj (by rw [← hφ_a, ← hw]; exact φ.apply_symm_apply (a 1))
    obtain ⟨b, hb⟩ : ∃ b : ZMod (2 * m), φ (xa 0) = xa b := by
      rcases h : φ (xa 0) with b | b
      · exfalso
        exact TauCeti.xa_notMem_quaternionRotations 0
          ((SetLike.ext_iff.mp (hchar.fixed φ) (xa 0)).mp (by
            rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, h]
            exact TauCeti.a_mem_quaternionRotations b))
      · exact ⟨b, rfl⟩
    refine ⟨⟨Multiplicative.ofAdd b, ⟨v, w, hvw, mul_comm v w ▸ hvw⟩⟩, MulEquiv.ext fun x ↦ ?_⟩
    rcases x with i | i
    · exact (hφ_a i).symm
    · simp only [quatAffineToMulAut_apply, quatAutOfAffine_xa, toAdd_ofAdd]
      rw [show xa i = xa 0 * a i by rw [QuaternionGroup.xa_mul_a, zero_add],
        map_mul, hb, hφ_a, QuaternionGroup.xa_mul_a, add_comm (v * i) b]

/-- Evaluation of `quatAffineMulEquivMulAut`. -/
@[simp] theorem quatAffineMulEquivMulAut_apply {m : ℕ} (hm : 3 ≤ m)
    (g : TauCeti.AffineGroup (ZMod (2 * m))) :
    quatAffineMulEquivMulAut hm g = quatAutOfAffine m g := rfl

/-- Isomorphism between $\mathrm{Aut}(Q_{4m})$ ($3 \le m$) and the $2 \times 2$ upper-triangular
matrix group `AffineUpperTriangular (2 * m)` (Theorem 2.9). -/
noncomputable def quatAutMulEquivUpperTriangular {m : ℕ} (hm : 3 ≤ m) :
    MulAut (QuaternionGroup m) ≃* AffineUpperTriangular (2 * m) :=
  (quatAffineMulEquivMulAut hm).symm.trans (affineMulEquivUpperTriangular (2 * m))

/-- Generator determination of automorphisms of `QuaternionGroup m` ($3 \le m$). -/
theorem quat_mulAut_existsUnique {m : ℕ} (hm : 3 ≤ m) (φ : MulAut (QuaternionGroup m)) :
    ∃! uv : (ZMod (2 * m))ˣ × ZMod (2 * m),
      φ (a 1) = (a 1) ^ (uv.1 : ZMod (2 * m)).val ∧
      φ (xa 0) = a (uv.2 : ZMod (2 * m)) * xa 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨g, rfl⟩ := (quatAffineMulEquivMulAut hm).surjective φ
  have happly : (quatAffineMulEquivMulAut hm) g = quatAutOfAffine m g :=
    quatAffineMulEquivMulAut_apply hm g
  refine ⟨⟨g.right, -g.left.toAdd⟩, ⟨?_, ?_⟩, fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_⟩
  · rw [happly, quatAutOfAffine_a, mul_one, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
  · rw [happly, quatAutOfAffine_xa, mul_zero, zero_add, QuaternionGroup.a_mul_xa, zero_sub, neg_neg]
  · rw [happly, quatAutOfAffine_a, mul_one, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val,
      QuaternionGroup.a.injEq] at hu
    rw [happly, quatAutOfAffine_xa, mul_zero, zero_add, QuaternionGroup.a_mul_xa, zero_sub,
      QuaternionGroup.xa.injEq] at hv
    exact Prod.ext (Units.ext hu.symm) (neg_eq_iff_eq_neg.mp hv.symm)

/-! ### 2. Order Isomorphism of $\mathrm{AutCl}(Q_{4m})$ for $m \ge 3$ (Section 2, Theorem 2.10) -/

/-- For $3 \le m$, every Type (1) cyclic subgroup `quatCyclicSubgroup m d` is characteristic. -/
theorem quatCyclicSubgroup_characteristic {m : ℕ} (hm : 3 ≤ m) (d : ℕ) :
    (quatCyclicSubgroup m d).Characteristic := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hmem (φ : MulAut (QuaternionGroup m)) (x : QuaternionGroup m)
      (hx : x ∈ quatCyclicSubgroup m d) : φ x ∈ quatCyclicSubgroup m d := by
    obtain ⟨g, rfl⟩ := (quatAffineMulEquivMulAut hm).surjective φ
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [quatAffineMulEquivMulAut_apply, quat_a_zpow, quatAutOfAffine_a]
    refine Subgroup.mem_zpowers_iff.mpr ⟨((g.right : ZMod (2 * m)) * (k : ZMod (2 * m))).val, ?_⟩
    rw [quat_a_zpow, Int.cast_natCast, ZMod.natCast_zmod_val]; congr 1; ring
  exact ⟨fun φ ↦ by ext x; exact ⟨fun hx ↦ by simpa using hmem φ⁻¹ (φ x) hx, hmem φ x⟩⟩

private lemma characteristic_map_eq {G : Type*} [Group G] (H : Subgroup G)
    (hH : H.Characteristic) (φ : MulAut G) : H.map φ.toMonoidHom = H := by
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact (SetLike.ext_iff.mp (hH.fixed φ) y).mpr hy,
    fun hx ↦ ⟨φ⁻¹ x, (SetLike.ext_iff.mp (hH.fixed φ⁻¹) x).mpr hx, by simp⟩⟩

/-- Every Type (2) dicyclic subgroup `quatDicyclicSubgroup m d i` is automorphic to
`quatDicyclicSubgroup m d 0`. -/
theorem autRel_quatDicyclicSubgroup_zero (m d i : ℕ) :
    AutRel (quatDicyclicSubgroup m d i) (quatDicyclicSubgroup m d 0) :=
  ⟨quatAutOfAffine m ⟨Multiplicative.ofAdd (-(i : ZMod (2 * m))), 1⟩, by
    rw [quatDicyclicSubgroup_def, quatDicyclicSubgroup_def, MonoidHom.map_closure, Set.image_pair]
    simp⟩

/-- Every generator-form Type (2) dicyclic subgroup `quatDicyclicGenSubgroup m d i` is automorphic
to `quatDicyclicGenSubgroup m d 0`. -/
theorem autRel_quatDicyclicGenSubgroup_zero (m d i : ℕ) :
    AutRel (quatDicyclicGenSubgroup m d i) (quatDicyclicGenSubgroup m d 0) :=
  ⟨quatAutOfAffine m ⟨Multiplicative.ofAdd (i : ZMod (2 * m)), 1⟩, by
    rw [quatDicyclicGenSubgroup_def, quatDicyclicGenSubgroup_def, MonoidHom.map_closure,
      Set.image_pair]
    simp [QuaternionGroup.a_mul_xa]⟩

private lemma div_two_mul_dvd_of_even {m c : ℕ} (hc : c ∣ 2 * m) (heven : Even c) :
    (2 * m) / c ∣ m := by
  obtain ⟨k, hk⟩ := heven
  have hk_m : k ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    (by rw [two_mul, ← hk]; exact hc)
  exact (show (2 * m) / c = m / k by
    rw [hk, ← two_mul]; exact Nat.mul_div_mul_left m k (by decide : 0 < 2)) ▸
    Nat.div_dvd_of_dvd hk_m

/-- Map a subgroup of `QuaternionGroup m` ($3 \le m$) to its invariant `(c, isDicyclic)` in
`QuatAutClSublattice m`. -/
noncomputable def quatSubgroupToModel (m : ℕ) (hm : 3 ≤ m)
    (H : Subgroup (QuaternionGroup m)) : QuatAutClSublattice m := by
  classical
  exact if hH : H ≤ quaternionRotations m then
    { div := ⟨Nat.card H, Nat.mem_divisors.mpr
        ⟨(QuaternionGroup.subgroup_eq_zpowers_a_of_le_rotations (by omega) hH).1, by omega⟩⟩
      isDicyclic := false, even_of_isDicyclic := fun h ↦ by cases h }
  else
    let R := H ⊓ quaternionRotations m
    { div := ⟨Nat.card R, Nat.mem_divisors.mpr
        ⟨(QuaternionGroup.subgroup_eq_zpowers_a_of_le_rotations (by omega)
          (inf_le_right : R ≤ quaternionRotations m)).1, by omega⟩⟩
      isDicyclic := true
      even_of_isDicyclic := fun _ ↦ ⟨Nat.card R / 2, by
        rw [← two_mul]; exact (QuaternionGroup.subgroup_closure_a_xa (by omega) hH).2.2.1⟩ }

/-- Canonical representative subgroup in `QuaternionGroup m` for `QuatAutClSublattice m`. -/
def quatModelToSubgroup (m : ℕ) (p : QuatAutClSublattice m) : Subgroup (QuaternionGroup m) :=
  if p.isDicyclic then quatDicyclicSubgroup m ((2 * m) / p.div.1) 0
  else quatCyclicSubgroup m ((2 * m) / p.div.1)

private lemma quatModelToSubgroup_inf_rotations {m : ℕ} (hm : 1 ≤ m)
    (p : QuatAutClSublattice m) :
    quatModelToSubgroup m p ⊓ quaternionRotations m =
      quatCyclicSubgroup m ((2 * m) / p.div.1) := by
  rcases p with ⟨c, _ | _, hb⟩
  · exact inf_of_le_left (quatCyclicSubgroup_le_rotations m _)
  · exact quatDicyclicSubgroup_inf_rotations hm (div_two_mul_dvd_of_even c.dvd_self (hb rfl)) 0

/-- Left-inverse property of `quatSubgroupToModel` after `quatModelToSubgroup`. -/
theorem quatModelToSubgroup_spec {m : ℕ} (hm : 3 ≤ m) (p : QuatAutClSublattice m) :
    quatSubgroupToModel m hm (quatModelToSubgroup m p) = p := by
  have hd_dvd : (2 * m) / p.div.1 ∣ 2 * m := Nat.div_dvd_of_dvd p.div.dvd_self
  have hdiv_c : (2 * m) / ((2 * m) / p.div.1) = p.div.1 :=
    Nat.div_div_self p.div.dvd_self (by omega)
  rcases p with ⟨c, _ | _, hb⟩ <;> dsimp [quatModelToSubgroup, quatSubgroupToModel] <;>
    split_ifs with hrot
  · exact QuatAutClSublattice.ext
      (Order.DivisorLattice.ext ((natCard_quatCyclicSubgroup (by omega) hd_dvd).trans hdiv_c)) rfl
  · exact absurd (quatCyclicSubgroup_le_rotations m _) hrot
  · exact absurd hrot (quatDicyclicSubgroup_not_le_rotations m _ 0)
  · apply QuatAutClSublattice.ext
    · apply Order.DivisorLattice.ext
      dsimp only
      rw [quatDicyclicSubgroup_inf_rotations (by omega)
        (div_two_mul_dvd_of_even c.dvd_self (hb rfl)) 0,
        natCard_quatCyclicSubgroup (by omega) hd_dvd, hdiv_c]
    · rfl

/-- `quatSubgroupToModel` is constant on automorphic equivalence classes. -/
theorem quatSubgroupToModel_congr {m : ℕ} (hm : 3 ≤ m)
    {H K : Subgroup (QuaternionGroup m)} (h : AutRel H K) :
    quatSubgroupToModel m hm H = quatSubgroupToModel m hm K := by
  have hchar := quatCharacteristicRotations hm; rcases h with ⟨φ, rfl⟩
  have hrot_iff : H.map φ.toMonoidHom ≤ quaternionRotations m ↔ H ≤ quaternionRotations m :=
    ⟨fun hle x hx ↦ (SetLike.ext_iff.mp (hchar.fixed φ) x).mp
        (hle (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)),
      by rintro hle _ ⟨x, hx, rfl⟩; exact (SetLike.ext_iff.mp (hchar.fixed φ) x).mpr (hle hx)⟩
  dsimp [quatSubgroupToModel]; split_ifs with h1 h2 h2
  · exact QuatAutClSublattice.ext
      (Order.DivisorLattice.ext (Nat.card_congr (φ.subgroupMap H).toEquiv)) rfl
  · exact absurd (hrot_iff.mpr h1) h2
  · exact absurd (hrot_iff.mp h2) h1
  · have hmap_inf : (H.map φ.toMonoidHom) ⊓ quaternionRotations m =
        (H ⊓ quaternionRotations m).map φ.toMonoidHom := by
      ext y; simp only [Subgroup.mem_inf, Subgroup.mem_map]
      exact ⟨by rintro ⟨⟨x, hx, rfl⟩, hy⟩
                exact ⟨x, ⟨hx, (SetLike.ext_iff.mp (hchar.fixed φ) x).mp hy⟩, rfl⟩,
             by rintro ⟨x, ⟨hx, hxR⟩, rfl⟩
                exact ⟨⟨x, hx, rfl⟩, (SetLike.ext_iff.mp (hchar.fixed φ) x).mpr hxR⟩⟩
    exact QuatAutClSublattice.ext (Order.DivisorLattice.ext (by
      change Nat.card ↥(H ⊓ quaternionRotations m) =
        Nat.card ↥(H.map φ.toMonoidHom ⊓ quaternionRotations m)
      rw [hmap_inf]; exact Nat.card_congr (φ.subgroupMap (H ⊓ quaternionRotations m)).toEquiv)) rfl

/-- Every subgroup is automorphic to its canonical model representative. -/
theorem autRel_quatModelToSubgroup {m : ℕ} (hm : 3 ≤ m) (H : Subgroup (QuaternionGroup m)) :
    AutRel (quatModelToSubgroup m (quatSubgroupToModel m hm H)) H := by
  by_cases hH : H ≤ quaternionRotations m
  · obtain ⟨d, ⟨hd2, hHeq⟩, _⟩ := subgroup_eq_quatCyclicSubgroup_of_le_rotations (by omega) hH
    have hdiv : (2 * m) / Nat.card H = d := by
      rw [hHeq, natCard_quatCyclicSubgroup (by omega) hd2]; exact Nat.div_div_self hd2 (by omega)
    rw [show quatModelToSubgroup m (quatSubgroupToModel m hm H) = H by
      unfold quatSubgroupToModel; split_ifs; dsimp [quatModelToSubgroup]; rw [hdiv, hHeq]]
    exact autRel_refl H
  · obtain ⟨⟨d, i⟩, ⟨hd, _, hHeq⟩, _⟩ :=
      subgroup_eq_quatDicyclicSubgroup_of_not_le_rotations (by omega) hH
    have hd2 : d ∣ 2 * m := dvd_mul_of_dvd_right hd 2
    have hdiv : (2 * m) / Nat.card ↥(H ⊓ quaternionRotations m) = d := by
      rw [hHeq, quatDicyclicSubgroup_inf_rotations (by omega) hd i,
        natCard_quatCyclicSubgroup (by omega) hd2]; exact Nat.div_div_self hd2 (by omega)
    rw [show quatModelToSubgroup m (quatSubgroupToModel m hm H) = quatDicyclicSubgroup m d 0 by
      unfold quatSubgroupToModel; split_ifs; dsimp [quatModelToSubgroup]; rw [hdiv], hHeq]
    exact autRel_symm (autRel_quatDicyclicSubgroup_zero m d i)

private lemma quatCyclicSubgroup_le_quatModelToSubgroup (m : ℕ) (p : QuatAutClSublattice m) :
    quatCyclicSubgroup m ((2 * m) / p.div.1) ≤ quatModelToSubgroup m p := by
  rcases p with ⟨c, _ | _, hb⟩
  · exact le_rfl
  · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))

/-- Order-reflection and order-preservation on model representatives. -/
theorem quatModelToSubgroup_le_iff {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (p q : QuatAutClSublattice m) :
    AutCl.mk (quatModelToSubgroup m p) ≤ AutCl.mk (quatModelToSubgroup m q) ↔ p ≤ q := by
  rcases p with ⟨c₁, b₁, hb₁⟩; rcases q with ⟨c₂, b₂, hb₂⟩
  have hd₂ : (2 * m) / c₂.1 ∣ 2 * m := Nat.div_dvd_of_dvd c₂.dvd_self
  have h1 : (2 * m) / c₁.1 * c₁.1 = 2 * m := Nat.div_mul_cancel c₁.dvd_self
  have h2 : (2 * m) / c₂.1 * c₂.1 = 2 * m := Nat.div_mul_cancel c₂.dvd_self
  have hdvd_iff : (2 * m) / c₂.1 ∣ (2 * m) / c₁.1 ↔ c₁.1 ∣ c₂.1 :=
    ⟨fun h ↦ (Nat.mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos hd₂ (by omega))).mp
      (by rw [h2.trans h1.symm]
          exact Nat.mul_dvd_mul_right h c₁.1),
     fun h ↦ (Nat.mul_dvd_mul_iff_right c₁.pos).mp
      (by rw [h1.trans h2.symm]
          exact Nat.mul_dvd_mul_left _ h)⟩
  change AutCl.mk (quatModelToSubgroup m ⟨c₁, b₁, hb₁⟩) ≤
      AutCl.mk (quatModelToSubgroup m ⟨c₂, b₂, hb₂⟩) ↔ c₁.1 ∣ c₂.1 ∧ b₁ ≤ b₂
  rw [AutCl.mk_le_mk_iff]; constructor
  · rintro ⟨φ, hle⟩
    have hmap := (Subgroup.map_mono (quatCyclicSubgroup_le_quatModelToSubgroup m ⟨c₁, b₁,
      hb₁⟩)).trans
      hle
    rw [characteristic_map_eq _ (quatCyclicSubgroup_characteristic hm _) φ] at hmap
    have hinf := le_inf hmap (quatCyclicSubgroup_le_rotations m _)
    rw [quatModelToSubgroup_inf_rotations (by omega) ⟨c₂, b₂, hb₂⟩,
      quatCyclicSubgroup_le_iff (by omega) hd₂, hdvd_iff] at hinf
    refine ⟨hinf, ?_⟩
    cases b₁
    · exact Bool.false_le _
    · cases b₂
      · exfalso
        exact TauCeti.xa_notMem_quaternionRotations 0
          ((SetLike.ext_iff.mp ((quatCharacteristicRotations hm).fixed φ) (xa 0)).mp
            (quatCyclicSubgroup_le_rotations m _ (hle (Subgroup.mem_map.mpr
              ⟨xa 0, Subgroup.subset_closure (by simp), rfl⟩))))
      · exact le_rfl
  · rintro ⟨hc, hb⟩; refine ⟨1, ?_⟩
    change (quatModelToSubgroup m ⟨c₁, b₁, hb₁⟩).map (MonoidHom.id _) ≤ _
    rw [Subgroup.map_id]
    have hcyc : quatCyclicSubgroup m ((2 * m) / c₁.1) ≤
        quatCyclicSubgroup m ((2 * m) / c₂.1) := by
      rw [quatCyclicSubgroup_le_iff (by omega) hd₂, hdvd_iff]; exact hc
    cases b₁
    · exact hcyc.trans (quatCyclicSubgroup_le_quatModelToSubgroup m ⟨c₂, b₂, hb₂⟩)
    · cases b₂
      · exact absurd hb (by decide)
      · dsimp [quatModelToSubgroup]; rw [quatDicyclicSubgroup_def, Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
            (hcyc (Subgroup.mem_zpowers _))
        · exact Subgroup.subset_closure (by simp)

/-- For $3 \le m$, explicit order isomorphism between `AutCl (QuaternionGroup m)` and the
sublattice `QuatAutClSublattice m` of $T(2m) \times \mathrm{Bool}$ (Theorem 2.10). -/
noncomputable def AutCl.quaternionOrderIso (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    AutCl (QuaternionGroup m) ≃o QuatAutClSublattice m where
  toFun := Quotient.lift (quatSubgroupToModel m hm) fun _ _ h ↦ quatSubgroupToModel_congr hm h
  invFun := fun p ↦ AutCl.mk (quatModelToSubgroup m p)
  left_inv := fun x ↦
    Quotient.inductionOn x fun H ↦ Quotient.sound (autRel_quatModelToSubgroup hm H)
  right_inv := fun p ↦ quatModelToSubgroup_spec hm p
  map_rel_iff' := fun {x y} ↦ Quotient.inductionOn₂ x y fun H K ↦ by
    have hH : AutCl.mk H = AutCl.mk (quatModelToSubgroup m (quatSubgroupToModel m hm H)) :=
      Quotient.sound (autRel_symm (autRel_quatModelToSubgroup hm H))
    have hK : AutCl.mk K = AutCl.mk (quatModelToSubgroup m (quatSubgroupToModel m hm K)) :=
      Quotient.sound (autRel_symm (autRel_quatModelToSubgroup hm K))
    change quatSubgroupToModel m hm H ≤ quatSubgroupToModel m hm K ↔ AutCl.mk H ≤ AutCl.mk K
    rw [hH, hK, quatModelToSubgroup_le_iff hm]

end Papers.arxiv_2511_00433

end
