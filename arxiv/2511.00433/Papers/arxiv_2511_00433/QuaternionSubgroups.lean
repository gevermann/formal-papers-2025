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
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup

/-!
# Order Model and Subgroup Classification of $Q_{4m}$

Formalizes the lattice structure on `QuatAutClSublattice m`, its canonical embedding as a
sublattice `quatSublattice m` of `Order.DivisorLattice (2 * m) × Bool`, and the complete
subgroup classification of `QuaternionGroup m` (Theorem 1.2) from `arXiv:2511.00433`.
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

open PaperLib
open QuaternionGroup (a xa)
open TauCeti (quaternionRotations)

/-! ### 1. Lattice Structure on `QuatAutClSublattice m` -/

/-- Partial order on `QuatAutClSublattice m` induced by `Order.DivisorLattice (2 * m) × Bool`. -/
instance instPartialOrderQuatAutClSublattice (m : ℕ) :
    PartialOrder (QuatAutClSublattice m) where
  le p q := p.div ≤ q.div ∧ p.isDicyclic ≤ q.isDicyclic
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := QuatAutClSublattice.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)

/-- Characterization of `≤` on `QuatAutClSublattice m`. -/
@[simp] theorem QuatAutClSublattice.le_iff {m : ℕ} {p q : QuatAutClSublattice m} :
    p ≤ q ↔ p.div ≤ q.div ∧ p.isDicyclic ≤ q.isDicyclic := Iff.rfl

/-- Distributive lattice structure on `QuatAutClSublattice m`. -/
instance instDistribLatticeQuatAutClSublattice (m : ℕ) :
    DistribLattice (QuatAutClSublattice m) where
  sup p q := ⟨p.div ⊔ q.div, p.isDicyclic || q.isDicyclic, fun h ↦ by
    rcases Bool.or_eq_true_eq_eq_true_or_eq_true _ _ ▸ h with hp | hq
    · exact even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp (p.even_of_isDicyclic hp)) (Nat.dvd_lcm_left _ _))
    · exact even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp (q.even_of_isDicyclic hq)) (Nat.dvd_lcm_right _ _))⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h1 h2 := ⟨sup_le h1.1 h2.1, sup_le h1.2 h2.2⟩
  inf p q := ⟨p.div ⊓ q.div, p.isDicyclic && q.isDicyclic, fun h ↦ by
    rcases Bool.and_eq_true_eq_eq_true_and_eq_true _ _ ▸ h with ⟨hp, hq⟩
    exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp (p.even_of_isDicyclic hp))
      (even_iff_two_dvd.mp (q.even_of_isDicyclic hq)))⟩
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right⟩
  le_inf _ _ _ h1 h2 := ⟨le_inf h1.1 h2.1, le_inf h1.2 h2.2⟩
  le_sup_inf _ _ _ := ⟨le_sup_inf, le_sup_inf⟩

/-- The sublattice of `Order.DivisorLattice (2 * m) × Bool` cut out by `b = true → Even c.1`. -/
def quatSublattice (m : ℕ) : Sublattice (Order.DivisorLattice (2 * m) × Bool) where
  carrier := {p | p.2 = true → Even p.1.1}
  supClosed' p hp q hq h := by
    rcases Bool.or_eq_true_eq_eq_true_or_eq_true _ _ ▸ h with hp' | hq'
    · exact even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp (hp hp')) (Nat.dvd_lcm_left _ _))
    · exact even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp (hq hq')) (Nat.dvd_lcm_right _ _))
  infClosed' p hp q hq h := by
    rcases Bool.and_eq_true_eq_eq_true_and_eq_true _ _ ▸ h with ⟨hp', hq'⟩
    exact even_iff_two_dvd.mpr
      (Nat.dvd_gcd (even_iff_two_dvd.mp (hp hp')) (even_iff_two_dvd.mp (hq hq')))

/-- Membership characterization for `quatSublattice m`. -/
@[simp] theorem mem_quatSublattice_iff {m : ℕ} {p : Order.DivisorLattice (2 * m) × Bool} :
    p ∈ quatSublattice m ↔ (p.2 = true → Even p.1.1) := Iff.rfl

/-- Canonical order isomorphism between `QuatAutClSublattice m` and `quatSublattice m`. -/
def QuatAutClSublattice.orderIsoSublattice (m : ℕ) :
    QuatAutClSublattice m ≃o quatSublattice m where
  toFun p := ⟨(p.div, p.isDicyclic), p.even_of_isDicyclic⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-! ### 2. Subgroup Classification of $Q_{4m}$ (Section 1, Theorem 1.2) -/

/-- Type (1) cyclic rotation subgroup $\langle a^d \rangle$ of `QuaternionGroup m`. -/
def quatCyclicSubgroup (m d : ℕ) : Subgroup (QuaternionGroup m) :=
  Subgroup.zpowers (a (d : ZMod (2 * m)))

/-- Unfolding equation for `quatCyclicSubgroup`. -/
theorem quatCyclicSubgroup_def (m d : ℕ) :
    quatCyclicSubgroup m d = Subgroup.zpowers (a (d : ZMod (2 * m))) := rfl

/-- Type (2) dicyclic non-rotation subgroup $\langle a^d, xa_i \rangle$ of `QuaternionGroup m`. -/
def quatDicyclicSubgroup (m d i : ℕ) : Subgroup (QuaternionGroup m) :=
  Subgroup.closure {a (d : ZMod (2 * m)), xa (i : ZMod (2 * m))}

/-- Unfolding equation for `quatDicyclicSubgroup`. -/
theorem quatDicyclicSubgroup_def (m d i : ℕ) :
    quatDicyclicSubgroup m d i = Subgroup.closure {a (d : ZMod (2 * m)), xa (i : ZMod (2 * m))} :=
  rfl

/-- Type (2) dicyclic subgroup in literal generator form $\langle x^d, x^i y \rangle$ of
`QuaternionGroup m`, matching Theorem 1.2(2). -/
def quatDicyclicGenSubgroup (m d i : ℕ) : Subgroup (QuaternionGroup m) :=
  Subgroup.closure {a (d : ZMod (2 * m)), a (i : ZMod (2 * m)) * xa 0}

/-- Unfolding equation for `quatDicyclicGenSubgroup`. -/
theorem quatDicyclicGenSubgroup_def (m d i : ℕ) :
    quatDicyclicGenSubgroup m d i =
      Subgroup.closure {a (d : ZMod (2 * m)), a (i : ZMod (2 * m)) * xa 0} := rfl

/-- At $i = 0$, `quatDicyclicGenSubgroup m d 0` coincides with `quatDicyclicSubgroup m d 0`. -/
@[simp] theorem quatDicyclicGenSubgroup_zero (m d : ℕ) :
    quatDicyclicGenSubgroup m d 0 = quatDicyclicSubgroup m d 0 := by
  simp [quatDicyclicGenSubgroup, quatDicyclicSubgroup]

/-- For $i \le d$, $\langle x^d, x^i y \rangle$ equals `quatDicyclicSubgroup m d (d - i)`. -/
theorem quatDicyclicGenSubgroup_eq_sub {m d i : ℕ} (hi : i ≤ d) :
    quatDicyclicGenSubgroup m d i = quatDicyclicSubgroup m d (d - i) := by
  have h1 : xa ((d - i : ℕ) : ZMod (2 * m)) =
      (a (i : ZMod (2 * m)) * xa 0) * a (d : ZMod (2 * m)) := by
    rw [QuaternionGroup.a_mul_xa, zero_sub, QuaternionGroup.xa_mul_a, Nat.cast_sub hi,
      neg_add_eq_sub]
  refine le_antisymm ?_ ?_
  · rw [quatDicyclicGenSubgroup, Subgroup.closure_le]; rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · rw [show a (i : ZMod (2 * m)) * xa 0 =
        xa ((d - i : ℕ) : ZMod (2 * m)) * (a (d : ZMod (2 * m)))⁻¹ by rw [h1, mul_inv_cancel_right]]
      exact mul_mem (Subgroup.subset_closure (by simp))
        (inv_mem (Subgroup.subset_closure (by simp)))
  · rw [quatDicyclicSubgroup, Subgroup.closure_le]; rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact h1 ▸ mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

/-- For $i < d$, `quatDicyclicGenSubgroup m d i` equals either `quatDicyclicSubgroup m d 0`
(when $i = 0$) or `quatDicyclicSubgroup m d (d - i)` (when $0 < i$). -/
theorem quatDicyclicGenSubgroup_eq_zero_or {m d i : ℕ} (hi : i < d) :
    (i = 0 ∧ quatDicyclicGenSubgroup m d i = quatDicyclicSubgroup m d 0) ∨
      (0 < i ∧ d - i < d ∧ quatDicyclicGenSubgroup m d i = quatDicyclicSubgroup m d (d - i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · exact Or.inl ⟨rfl, quatDicyclicGenSubgroup_zero m d⟩
  · exact Or.inr ⟨hp, Nat.sub_lt (by omega) hp, quatDicyclicGenSubgroup_eq_sub (Nat.le_of_lt hi)⟩

/-- Re-indexing `quatDicyclicSubgroup m d i` as `QuaternionGroup.dicyclicSubgroup`. -/
theorem quatDicyclicSubgroup_eq_dicyclicSubgroup {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (i : ℕ) :
    quatDicyclicSubgroup m d i =
      QuaternionGroup.dicyclicSubgroup m (m / d) (i : ZMod (2 * m)) := by
  rw [quatDicyclicSubgroup, QuaternionGroup.dicyclicSubgroup_def, Nat.div_div_self hd (by omega)]

/-- Re-indexing `quatDicyclicGenSubgroup m d i` as `QuaternionGroup.dicyclicSubgroup`. -/
theorem quatDicyclicGenSubgroup_eq_dicyclicSubgroup {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (i : ℕ) :
    quatDicyclicGenSubgroup m d i =
      QuaternionGroup.dicyclicSubgroup m (m / d) (-(i : ZMod (2 * m))) := by
  rw [quatDicyclicGenSubgroup, QuaternionGroup.dicyclicSubgroup_def, Nat.div_div_self hd (by omega),
    QuaternionGroup.a_mul_xa, zero_sub]

private lemma castHom_eq_iff_of_eq {n k₁ k₂ : ℕ} (h₁ : k₁ ∣ n) (h₂ : k₂ ∣ n) (hk : k₁ = k₂)
    (x y : ZMod n) :
    ZMod.castHom h₁ (ZMod k₁) x = ZMod.castHom h₁ (ZMod k₁) y ↔
      ZMod.castHom h₂ (ZMod k₂) x = ZMod.castHom h₂ (ZMod k₂) y := by subst hk; rfl

/-- Every Type (1) subgroup `quatCyclicSubgroup m d` is cyclic. -/
theorem isCyclic_quatCyclicSubgroup (m d : ℕ) : IsCyclic (quatCyclicSubgroup m d) := by
  rw [quatCyclicSubgroup]; infer_instance

/-- Integer-power formula for rotation elements `QuaternionGroup.a i`. -/
theorem quat_a_zpow (m : ℕ) (i : ZMod (2 * m)) (k : ℤ) :
    (a i : QuaternionGroup m) ^ k = a (i * (k : ZMod (2 * m))) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, ih, QuaternionGroup.a_mul_a]; congr 1; push_cast; ring
  | pred k ih =>
    rw [zpow_sub_one, ih, show (a i : QuaternionGroup m)⁻¹ = a (-i) from
      inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel,
        QuaternionGroup.a_zero]), QuaternionGroup.a_mul_a]
    congr 1; push_cast; ring

/-- Order of `QuaternionGroup.a (d : ZMod (2 * m))` when $1 \le m$ and $d \mid 2m$. -/
theorem orderOf_a_nat {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ 2 * m) :
    orderOf (a (d : ZMod (2 * m)) : QuaternionGroup m) = (2 * m) / d := by
  have : NeZero m := ⟨by omega⟩
  rw [← QuaternionGroup.a_one_pow, orderOf_pow, QuaternionGroup.orderOf_a_one, Nat.gcd_eq_right hd]

/-- Cardinality of a Type (1) cyclic subgroup $\langle a^d \rangle$ ($1 \le m$, $d \mid 2m$). -/
theorem natCard_quatCyclicSubgroup {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ 2 * m) :
    Nat.card (quatCyclicSubgroup m d) = (2 * m) / d := by
  rw [quatCyclicSubgroup, Nat.card_zpowers, orderOf_a_nat hm hd]

/-- Index of a Type (1) cyclic subgroup $\langle a^d \rangle$ in `QuaternionGroup m`
($1 \le m$, $d \mid 2m$). -/
theorem index_quatCyclicSubgroup {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ 2 * m) :
    (quatCyclicSubgroup m d).index = 2 * d := by
  have hmul := Subgroup.card_mul_index (quatCyclicSubgroup m d)
  rw [natCard_quatCyclicSubgroup hm hd, QuaternionGroup.nat_card] at hmul
  have hpos : 0 < (2 * m) / d :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_dvd_of_pos hd (by omega))
  exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans (by
    calc 4 * m = ((2 * m) / d * d) * 2 := by rw [Nat.div_mul_cancel hd]; ring
      _ = (2 * m) / d * (2 * d) := by ring))

/-- Every Type (1) subgroup lies inside `TauCeti.quaternionRotations m`. -/
@[simp] theorem quatCyclicSubgroup_le_rotations (m d : ℕ) :
    quatCyclicSubgroup m d ≤ quaternionRotations m :=
  Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)

/-- Inclusion of Type (1) subgroups corresponds to reverse divisibility of step sizes. -/
theorem quatCyclicSubgroup_le_iff {m d₁ d₂ : ℕ} (hm : 1 ≤ m) (hd₂ : d₂ ∣ 2 * m) :
    quatCyclicSubgroup m d₁ ≤ quatCyclicSubgroup m d₂ ↔ d₂ ∣ d₁ := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [quatCyclicSubgroup, Subgroup.zpowers_le]
  refine ⟨fun hmem ↦ ?_, fun ⟨k, hk⟩ ↦ Subgroup.mem_zpowers_iff.mpr
    ⟨(k : ℤ), by rw [quat_a_zpow, Int.cast_natCast, ← Nat.cast_mul, ← hk]⟩⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem; rw [quat_a_zpow] at hk
  have h0 : ZMod.castHom hd₂ (ZMod d₂) (d₁ : ZMod (2 * m)) = 0 := by
    rw [← QuaternionGroup.a.inj hk, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  rwa [map_natCast, ZMod.natCast_eq_zero_iff] at h0

/-- Every subgroup contained in `TauCeti.quaternionRotations m` ($1 \le m$) equals
`quatCyclicSubgroup m d` for a unique divisor $d \mid 2m$. -/
theorem subgroup_eq_quatCyclicSubgroup_of_le_rotations {m : ℕ} (hm : 1 ≤ m)
    {H : Subgroup (QuaternionGroup m)} (hH : H ≤ quaternionRotations m) :
    ∃! d : ℕ, d ∣ 2 * m ∧ H = quatCyclicSubgroup m d := by
  obtain ⟨hc_dvd, hHeq⟩ := QuaternionGroup.subgroup_eq_zpowers_a_of_le_rotations (by omega) hH
  refine ⟨(2 * m) / Nat.card H, ⟨Nat.div_dvd_of_dvd hc_dvd, hHeq⟩, ?_⟩
  rintro d' ⟨hd'_dvd, rfl⟩
  rw [natCard_quatCyclicSubgroup hm hd'_dvd, Nat.div_div_self hd'_dvd (by omega)]

/-- Membership of a rotation `a r` in `quatDicyclicSubgroup m d i` ($1 \le m$, $d \mid m$). -/
theorem mem_quatDicyclicSubgroup_a_iff {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (i : ℕ)
    (r : ZMod (2 * m)) :
    a r ∈ quatDicyclicSubgroup m d i ↔
      ZMod.castHom (dvd_mul_of_dvd_right hd 2) (ZMod d) r = 0 := by
  rw [quatDicyclicSubgroup_eq_dicyclicSubgroup hm hd,
    QuaternionGroup.mem_dicyclicSubgroup_a_iff (by omega) (Nat.div_dvd_of_dvd hd)]
  simpa only [map_zero] using castHom_eq_iff_of_eq
    (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd (Nat.div_dvd_of_dvd hd)) 2)
    (dvd_mul_of_dvd_right hd 2) (Nat.div_div_self hd (by omega)) r 0

/-- Membership of a non-rotation `xa k` in `quatDicyclicSubgroup m d i` ($1 \le m$, $d \mid m$). -/
theorem mem_quatDicyclicSubgroup_xa_iff {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (i : ℕ)
    (k : ZMod (2 * m)) :
    xa k ∈ quatDicyclicSubgroup m d i ↔
      ZMod.castHom (dvd_mul_of_dvd_right hd 2) (ZMod d) k =
        ZMod.castHom (dvd_mul_of_dvd_right hd 2) (ZMod d) (i : ZMod (2 * m)) := by
  rw [quatDicyclicSubgroup_eq_dicyclicSubgroup hm hd,
    QuaternionGroup.mem_dicyclicSubgroup_xa_iff (by omega) (Nat.div_dvd_of_dvd hd)]
  exact castHom_eq_iff_of_eq
    (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd (Nat.div_dvd_of_dvd hd)) 2)
    (dvd_mul_of_dvd_right hd 2) (Nat.div_div_self hd (by omega)) k (i : ZMod (2 * m))

/-- No Type (2) dicyclic subgroup lies inside `TauCeti.quaternionRotations m`. -/
@[simp] theorem quatDicyclicSubgroup_not_le_rotations (m d i : ℕ) :
    ¬ quatDicyclicSubgroup m d i ≤ quaternionRotations m := fun hle ↦
  TauCeti.xa_notMem_quaternionRotations (i : ZMod (2 * m))
    (hle (Subgroup.subset_closure (by simp)))

/-- No Type (2) generator subgroup lies inside `TauCeti.quaternionRotations m`. -/
@[simp] theorem quatDicyclicGenSubgroup_not_le_rotations (m d i : ℕ) :
    ¬ quatDicyclicGenSubgroup m d i ≤ quaternionRotations m := fun hle ↦ by
  have hmem := hle (Subgroup.subset_closure (by simp : a (i : ZMod (2 * m)) * xa 0 ∈ _))
  rw [QuaternionGroup.a_mul_xa] at hmem; exact TauCeti.xa_notMem_quaternionRotations _ hmem

/-- Intersection of `quatDicyclicSubgroup m d i` with `TauCeti.quaternionRotations m` is
`quatCyclicSubgroup m d`. -/
@[simp] theorem quatDicyclicSubgroup_inf_rotations {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (i : ℕ) :
    quatDicyclicSubgroup m d i ⊓ quaternionRotations m = quatCyclicSubgroup m d := by
  rw [quatDicyclicSubgroup_eq_dicyclicSubgroup hm hd,
    QuaternionGroup.dicyclicSubgroup_inf_rotations (by omega) (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd (by omega), quatCyclicSubgroup]

/-- Every Type (2) dicyclic subgroup `quatDicyclicSubgroup m d i` ($1 \le m$, $d \mid m$) is
isomorphic to `QuaternionGroup (m / d)`. -/
noncomputable def quatDicyclicSubgroupMulEquiv {m d i : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) :
    quatDicyclicSubgroup m d i ≃* QuaternionGroup (m / d) :=
  (MulEquiv.subgroupCongr (quatDicyclicSubgroup_eq_dicyclicSubgroup hm hd i)).trans
    (QuaternionGroup.dicyclicSubgroupMulEquiv (by omega) (Nat.div_dvd_of_dvd hd) (i : ZMod (2 * m)))

/-- Every generator-form Type (2) dicyclic subgroup `quatDicyclicGenSubgroup m d i`
($1 \le m$, $d \mid m$) is isomorphic to `QuaternionGroup (m / d)`. -/
noncomputable def quatDicyclicGenSubgroupMulEquiv {m d i : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) :
    quatDicyclicGenSubgroup m d i ≃* QuaternionGroup (m / d) :=
  (MulEquiv.subgroupCongr (quatDicyclicGenSubgroup_eq_dicyclicSubgroup hm hd i)).trans
    (QuaternionGroup.dicyclicSubgroupMulEquiv (by omega) (Nat.div_dvd_of_dvd hd)
      (-(i : ZMod (2 * m))))

/-- Cardinality of a Type (2) subgroup $\langle a^d, xa_i \rangle$ ($1 \le m$, $d \mid m$). -/
theorem natCard_quatDicyclicSubgroup {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (i : ℕ) :
    Nat.card (quatDicyclicSubgroup m d i) = (4 * m) / d := by
  rw [quatDicyclicSubgroup_eq_dicyclicSubgroup hm hd,
    QuaternionGroup.natCard_dicyclicSubgroup (by omega) (Nat.div_dvd_of_dvd hd),
    Nat.mul_div_assoc 4 hd]

/-- Cardinality of a generator-form Type (2) subgroup $\langle x^d, x^i y \rangle$
($1 \le m$, $d \mid m$). -/
theorem natCard_quatDicyclicGenSubgroup {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (i : ℕ) :
    Nat.card (quatDicyclicGenSubgroup m d i) = (4 * m) / d := by
  rw [quatDicyclicGenSubgroup_eq_dicyclicSubgroup hm hd,
    QuaternionGroup.natCard_dicyclicSubgroup (by omega) (Nat.div_dvd_of_dvd hd),
    Nat.mul_div_assoc 4 hd]

private lemma index_of_natCard_eq_four_mul_div {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m)
    {H : Subgroup (QuaternionGroup m)} (hcard : Nat.card H = (4 * m) / d) : H.index = d := by
  have hd4 : d ∣ 4 * m := dvd_mul_of_dvd_right hd 4
  have hmul := Subgroup.card_mul_index H; rw [hcard, QuaternionGroup.nat_card] at hmul
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.div_pos (Nat.le_of_dvd (by omega) hd4) (Nat.pos_of_dvd_of_pos hd (by omega)))
    (hmul.trans (Nat.div_mul_cancel hd4).symm)

/-- Index of a Type (2) dicyclic subgroup $\langle a^d, xa_i \rangle$ in `QuaternionGroup m`
($1 \le m$, $d \mid m$). -/
theorem index_quatDicyclicSubgroup {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (i : ℕ) :
    (quatDicyclicSubgroup m d i).index = d :=
  index_of_natCard_eq_four_mul_div hm hd (natCard_quatDicyclicSubgroup hm hd i)

/-- Index of a generator-form Type (2) dicyclic subgroup $\langle x^d, x^i y \rangle$ in
`QuaternionGroup m` ($1 \le m$, $d \mid m$). -/
theorem index_quatDicyclicGenSubgroup {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) (i : ℕ) :
    (quatDicyclicGenSubgroup m d i).index = d :=
  index_of_natCard_eq_four_mul_div hm hd (natCard_quatDicyclicGenSubgroup hm hd i)

/-- Every non-rotation subgroup of `QuaternionGroup m` ($1 \le m$) equals
`quatDicyclicSubgroup m d i` for a unique pair $(d, i)$ with $d \mid m$ and $0 \le i < d$. -/
theorem subgroup_eq_quatDicyclicSubgroup_of_not_le_rotations {m : ℕ} (hm : 1 ≤ m)
    {H : Subgroup (QuaternionGroup m)} (hH : ¬ H ≤ quaternionRotations m) :
    ∃! p : ℕ × ℕ, p.1 ∣ m ∧ p.2 < p.1 ∧ H = quatDicyclicSubgroup m p.1 p.2 := by
  let q := QuaternionGroup.nonRotationSubgroupEquiv (by omega : 0 < m) ⟨H, hH⟩
  have hq_dvd : q.1.1 ∣ m := Nat.dvd_of_mem_divisors q.1.2
  have hd_m : m / q.1.1 ∣ m := Nat.div_dvd_of_dvd hq_dvd
  have : NeZero (m / q.1.1) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) (Nat.pos_of_dvd_of_pos hq_dvd (by omega))).ne'⟩
  have hHeq : H = quatDicyclicSubgroup m (m / q.1.1) q.2.val := by
    rw [quatDicyclicSubgroup_eq_dicyclicSubgroup hm hd_m, Nat.div_div_self hq_dvd (by omega)]
    exact (congrArg Subtype.val
      ((QuaternionGroup.nonRotationSubgroupEquiv (by omega : 0 < m)).symm_apply_apply
        ⟨H, hH⟩)).symm
  refine ⟨⟨m / q.1.1, q.2.val⟩, ⟨hd_m, q.2.val_lt, hHeq⟩, ?_⟩
  rintro ⟨d', i'⟩ ⟨hd'_m, hi'_lt, hHeq'⟩
  have hd'_eq : d' = m / q.1.1 := by
    have hidx := congrArg Subgroup.index hHeq'
    rwa [hHeq, index_quatDicyclicSubgroup hm hd'_m i',
      index_quatDicyclicSubgroup hm hd_m q.2.val, eq_comm] at hidx
  subst d'
  have hval := congrArg ZMod.val ((mem_quatDicyclicSubgroup_xa_iff hm hd_m q.2.val
    (i' : ZMod (2 * m))).mp (by rw [← hHeq, hHeq']; exact Subgroup.subset_closure (by simp)))
  rw [map_natCast, map_natCast, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt hi'_lt, Nat.mod_eq_of_lt q.2.val_lt] at hval
  exact Prod.ext rfl hval

private lemma sigma_fin_eq {n : ℕ} {a b : Order.DivisorLattice n} {x : Fin a.1} {y : Fin b.1}
    (h1 : a = b) (h2 : x.val = y.val) :
    (⟨a, x⟩ : (d : Order.DivisorLattice n) × Fin d.1) = ⟨b, y⟩ := by
  subst h1; exact congrArg (Sigma.mk a) (Fin.ext h2)

/-- Explicit bijection between
`Order.DivisorLattice (2 * m) ⊕ (d : Order.DivisorLattice m) × Fin d.1`
and `Subgroup (QuaternionGroup m)` for $1 \le m$. -/
noncomputable def quatSubgroupClassificationEquiv {m : ℕ} (hm : 1 ≤ m) :
    (Order.DivisorLattice (2 * m) ⊕ (d : Order.DivisorLattice m) × Fin d.1) ≃
      Subgroup (QuaternionGroup m) := by
  classical
  exact
    { toFun := Sum.elim (fun d ↦ quatCyclicSubgroup m d.1)
        (fun p ↦ quatDicyclicSubgroup m p.1.1 p.2.val)
      invFun := fun H ↦
        if hH : H ≤ quaternionRotations m then
          let s := subgroup_eq_quatCyclicSubgroup_of_le_rotations hm hH
          .inl ⟨s.choose, Nat.mem_divisors.mpr ⟨s.choose_spec.1.1, by omega⟩⟩
        else
          let s := subgroup_eq_quatDicyclicSubgroup_of_not_le_rotations hm hH
          .inr ⟨⟨s.choose.1, Nat.mem_divisors.mpr ⟨s.choose_spec.1.1, by omega⟩⟩,
            ⟨s.choose.2, s.choose_spec.1.2.1⟩⟩
      left_inv := by
        rintro (d | ⟨d, i⟩) <;> dsimp only [Sum.elim] <;> split_ifs with h
        · generalize_proofs s
          exact congrArg Sum.inl
            (Order.DivisorLattice.ext (s.choose_spec.2 d.1 ⟨d.dvd_self, rfl⟩).symm)
        · exact absurd (quatCyclicSubgroup_le_rotations m d.1) h
        · exact absurd h (quatDicyclicSubgroup_not_le_rotations m d.1 i.val)
        · generalize_proofs s
          have hp := s.choose_spec.2 (d.1, i.val) ⟨d.dvd_self, i.isLt, rfl⟩
          exact congrArg Sum.inr
            (sigma_fin_eq (Order.DivisorLattice.ext (congrArg Prod.fst hp).symm)
              (congrArg Prod.snd hp).symm)
      right_inv := fun H ↦ by
        dsimp only; split_ifs with h <;> generalize_proofs s
        · exact s.choose_spec.1.2.symm
        · exact s.choose_spec.1.2.2.symm }

/-- **Complete subgroup classification of $Q_{4m}$**: for $1 \le m$, every subgroup
$H \le \mathrm{QuaternionGroup}\ m$ belongs uniquely to either `quatCyclicSubgroup m d`
($d \mid 2m$) or `quatDicyclicSubgroup m d i` ($d \mid m$, $0 \le i < d$). -/
theorem quat_subgroup_classification {m : ℕ} (hm : 1 ≤ m) (H : Subgroup (QuaternionGroup m)) :
    (∃! d : ℕ, d ∣ 2 * m ∧ H = quatCyclicSubgroup m d) ∨
      (∃! p : ℕ × ℕ, p.1 ∣ m ∧ p.2 < p.1 ∧ H = quatDicyclicSubgroup m p.1 p.2) := by
  classical
  exact if hH : H ≤ quaternionRotations m then
    Or.inl (subgroup_eq_quatCyclicSubgroup_of_le_rotations hm hH)
  else Or.inr (subgroup_eq_quatDicyclicSubgroup_of_not_le_rotations hm hH)

private lemma quatDicyclicGenSubgroup_invIdx_spec {m d k : ℕ} (hk : k < d) :
    (if k = 0 then 0 else d - k) < d ∧
      quatDicyclicGenSubgroup m d (if k = 0 then 0 else d - k) = quatDicyclicSubgroup m d k := by
  split_ifs with h0
  · subst h0; exact ⟨hk, quatDicyclicGenSubgroup_zero m d⟩
  · exact ⟨Nat.sub_lt (by omega) (Nat.pos_of_ne_zero h0),
      (quatDicyclicGenSubgroup_eq_sub (Nat.sub_le d k)).trans
        (by rw [Nat.sub_sub_self (Nat.le_of_lt hk)])⟩

/-- **Generator-form subgroup classification of $Q_{4m}$**: for $1 \le m$, every subgroup
$H \le \mathrm{QuaternionGroup}\ m$ belongs uniquely to either `quatCyclicSubgroup m d`
($d \mid 2m$) or `quatDicyclicGenSubgroup m d i` ($d \mid m$, $0 \le i < d$). -/
theorem quatDicyclicGenSubgroup_classification {m : ℕ} (hm : 1 ≤ m)
    (H : Subgroup (QuaternionGroup m)) :
    (∃! d : ℕ, d ∣ 2 * m ∧ H = quatCyclicSubgroup m d) ∨
      (∃! p : ℕ × ℕ, p.1 ∣ m ∧ p.2 < p.1 ∧ H = quatDicyclicGenSubgroup m p.1 p.2) := by
  by_cases hH : H ≤ quaternionRotations m
  · exact Or.inl (subgroup_eq_quatCyclicSubgroup_of_le_rotations hm hH)
  · right
    obtain ⟨⟨d, j⟩, ⟨hd, hj, hHeq⟩, hj_uniq⟩ :=
      subgroup_eq_quatDicyclicSubgroup_of_not_le_rotations hm hH
    obtain ⟨hi_lt, hgen_j⟩ := quatDicyclicGenSubgroup_invIdx_spec (m := m) hj
    refine ⟨⟨d, if j = 0 then 0 else d - j⟩, ⟨hd, hi_lt, hHeq.trans hgen_j.symm⟩, ?_⟩
    rintro ⟨d', i'⟩ ⟨hd', hi', hHeq'⟩
    have hgen := (quatDicyclicGenSubgroup_invIdx_spec (m := m)
      (quatDicyclicGenSubgroup_invIdx_spec (m := m) hi').1).2
    have hinv : (if (if i' = 0 then 0 else d' - i') = 0 then 0
        else d' - (if i' = 0 then 0 else d' - i')) = i' := by split_ifs <;> omega
    rw [hinv] at hgen
    have hp := hj_uniq (d', if i' = 0 then 0 else d' - i') ⟨hd', (by split_ifs <;> omega),
      hHeq'.trans hgen⟩
    have hd'_eq : d' = d := congrArg Prod.fst hp; subst d'
    have hj'_eq : (if i' = 0 then 0 else d - i') = j := congrArg Prod.snd hp
    refine Prod.ext rfl ?_; split_ifs at hj'_eq ⊢ <;> omega

/-- **Complete generator-form subgroup classification of $Q_{4m}$ (Theorem 1.2)**: for $1 \le m$,
every subgroup of `QuaternionGroup m` is cyclic or dicyclic, occurs uniquely in the disjoint
listing `quatCyclicSubgroup m d` ($d \mid 2m$) or `quatDicyclicGenSubgroup m d i`
($d \mid m$, $0 \le i < d$), has index $2d$ in Type (1), and is isomorphic to
`QuaternionGroup (m / d)` of index $d$ in Type (2). -/
theorem quat_gen_subgroup_classification {m : ℕ} (hm : 1 ≤ m) (H : Subgroup (QuaternionGroup m)) :
    (IsCyclic H ∨ ∃ k : ℕ, 0 < k ∧ Nonempty (H ≃* QuaternionGroup k)) ∧
      (∃! x : Order.DivisorLattice (2 * m) ⊕ (d : Order.DivisorLattice m) × Fin d.1,
        H = Sum.elim (fun d ↦ quatCyclicSubgroup m d.1)
          (fun p ↦ quatDicyclicGenSubgroup m p.1.1 p.2.val) x) ∧
      (∀ d : Order.DivisorLattice (2 * m), H = quatCyclicSubgroup m d.1 →
        IsCyclic H ∧ H.index = 2 * d.1) ∧
      (∀ (d : Order.DivisorLattice m) (i : Fin d.1), H = quatDicyclicGenSubgroup m d.1 i.val →
        Nonempty (H ≃* QuaternionGroup (m / d.1)) ∧ H.index = d.1) := by
  refine ⟨?_, ?_, fun d h ↦ h ▸ ⟨isCyclic_quatCyclicSubgroup m d.1,
    index_quatCyclicSubgroup hm d.dvd_self⟩, fun d i h ↦ h ▸
      ⟨⟨quatDicyclicGenSubgroupMulEquiv hm d.dvd_self⟩,
        index_quatDicyclicGenSubgroup hm d.dvd_self i.val⟩⟩
  · rcases QuaternionGroup.isCyclic_or_exists_dvd_mulEquiv_quaternionGroup (by omega) H with
      hc | ⟨k, hk2, -, he⟩
    · exact Or.inl hc
    · exact Or.inr ⟨k, by omega, he⟩
  · rcases quatDicyclicGenSubgroup_classification hm H with
      ⟨d, ⟨hd, hHeq⟩, huniq⟩ | ⟨⟨d, i⟩, ⟨hd, hi, hHeq⟩, huniq⟩
    · refine ⟨.inl ⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩⟩, hHeq, fun x hEq ↦ ?_⟩
      rcases x with d' | ⟨d', i'⟩ <;> dsimp only [Sum.elim] at hEq
      · exact congrArg Sum.inl (Order.DivisorLattice.ext (huniq d'.1 ⟨d'.dvd_self, hEq⟩))
      · exact absurd (hEq ▸ hHeq ▸ quatCyclicSubgroup_le_rotations m d)
          (quatDicyclicGenSubgroup_not_le_rotations m d'.1 i'.val)
    · refine ⟨.inr ⟨⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩⟩, ⟨i, hi⟩⟩, hHeq, fun x hEq ↦ ?_⟩
      rcases x with d' | ⟨d', i'⟩ <;> dsimp only [Sum.elim] at hEq
      · exact absurd (hHeq ▸ hEq ▸ quatCyclicSubgroup_le_rotations m d'.1)
          (quatDicyclicGenSubgroup_not_le_rotations m d i)
      · have hp := huniq (d'.1, i'.val) ⟨d'.dvd_self, i'.isLt, hEq⟩
        exact congrArg Sum.inr
          (sigma_fin_eq (Order.DivisorLattice.ext (congrArg Prod.fst hp)) (congrArg Prod.snd hp))

end Papers.arxiv_2511_00433

end
