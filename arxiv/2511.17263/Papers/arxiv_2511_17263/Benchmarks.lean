module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibtsam A. R. Alroily and Brahim Chaourar,
   "A super-multiplicative inequality for the number of finite unlabeled arbitrary and T_0
   topologies", arXiv:2511.17263 (v1), https://arxiv.org/abs/2511.17263v1. Original paper copyright
   (c) 2025 Ibtsam A. R. Alroily and Brahim Chaourar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_17263.Supermultiplicative

/-!
# Ground-Set Independence, Exact OEIS Evaluations, Growth Bounds, and Finite Posets

Ground-set cardinality independence for labeled finite and $T_0$ topologies, exact $n = 0, 1, 2$
evaluations matching OEIS A000798, A001930, A001035, and A000112, exponential growth lower bounds
($f(2k) \ge 3^k$ and $f_0(2k) \ge 2^k$), and the bijection between finite $T_0$ topologies and
finite posets yielding the corresponding super-multiplicative inequalities for labeled and
unlabeled posets for Ibtsam A. R. Alroily and Brahim Chaourar, *A super-multiplicative inequality
for the number of finite unlabeled arbitrary and $T_0$ topologies* (`arXiv:2511.17263v1`).

## Main declarations

* **Ground-set independence**:
  - `Papers.arxiv_2511_17263.card_isFiniteTopologyOn_eq`,
    `Papers.arxiv_2511_17263.card_isT0TopologyOn_eq`: independence of the number of finite (and
    $T_0$) topologies on `E` from the carrier set `E` of given cardinality `E.ncard`.
* **Exact small-$n$ counts and exponential lower bounds**:
  - `Papers.arxiv_2511_17263.labeledTopologyCount_zero`,
    `Papers.arxiv_2511_17263.labeledTopologyCount_one`,
    `Papers.arxiv_2511_17263.labeledTopologyCount_two`,
    `Papers.arxiv_2511_17263.unlabeledTopologyCount_zero`,
    `Papers.arxiv_2511_17263.unlabeledTopologyCount_one`,
    `Papers.arxiv_2511_17263.unlabeledTopologyCount_two`,
    `Papers.arxiv_2511_17263.labeledT0TopologyCount_zero`,
    `Papers.arxiv_2511_17263.labeledT0TopologyCount_one`,
    `Papers.arxiv_2511_17263.labeledT0TopologyCount_two`,
    `Papers.arxiv_2511_17263.unlabeledT0TopologyCount_zero`,
    `Papers.arxiv_2511_17263.unlabeledT0TopologyCount_one`,
    `Papers.arxiv_2511_17263.unlabeledT0TopologyCount_two`.
  - `Papers.arxiv_2511_17263.three_mul_unlabeledTopologyCount_le`,
    `Papers.arxiv_2511_17263.three_mul_unlabeledTopologyCount_sub_two_le`,
    `Papers.arxiv_2511_17263.three_pow_le_unlabeledTopologyCount_two_mul`,
    `Papers.arxiv_2511_17263.two_pow_le_unlabeledT0TopologyCount_two_mul`,
    `Papers.arxiv_2511_17263.nine_le_unlabeledTopologyCount_four`,
    `Papers.arxiv_2511_17263.four_le_unlabeledT0TopologyCount_four`.
* **Finite $T_0$ topologies and finite posets**:
  - `Papers.arxiv_2511_17263.upperSetTopology`,
    `Papers.arxiv_2511_17263.t0TopologyEquivPartialOrder`,
    `Papers.arxiv_2511_17263.orderIsoSetoid`, `Papers.arxiv_2511_17263.UnlabeledPoset`,
    `Papers.arxiv_2511_17263.unlabeledT0TopologyEquivUnlabeledPoset`,
    `Papers.arxiv_2511_17263.labeledPosetCount`, `Papers.arxiv_2511_17263.unlabeledPosetCount`,
    `Papers.arxiv_2511_17263.labeledPosetCount_eq_labeledT0TopologyCount`,
    `Papers.arxiv_2511_17263.unlabeledPosetCount_eq_unlabeledT0TopologyCount`,
    `Papers.arxiv_2511_17263.unlabeledPosetCount_mul_le`,
    `Papers.arxiv_2511_17263.labeledPosetCount_mul_le`.

## Source correspondence

- `Axioms_TmnInequality.tex` (`arXiv:2511.17263v1`), Section 1
  (line 53) and Section 4 (Conclusion, line 237):
  - Section 1, line 53 ($f(2) = 3$, $f(n) \ge 3 f(n - 2)$, exponential growth):
    `Papers.arxiv_2511_17263.unlabeledTopologyCount_two`,
    `Papers.arxiv_2511_17263.three_mul_unlabeledTopologyCount_le`,
    `Papers.arxiv_2511_17263.three_mul_unlabeledTopologyCount_sub_two_le`,
    `Papers.arxiv_2511_17263.three_pow_le_unlabeledTopologyCount_two_mul`.
  - Section 4, line 237 (one-to-one correspondence between finite $T_0$ topologies and posets,
    yielding the super-multiplicative inequality for non-isomorphic posets):
    `Papers.arxiv_2511_17263.t0TopologyEquivPartialOrder`,
    `Papers.arxiv_2511_17263.unlabeledT0TopologyEquivUnlabeledPoset`,
    `Papers.arxiv_2511_17263.unlabeledPosetCount_mul_le`,
    `Papers.arxiv_2511_17263.labeledPosetCount_mul_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17263

/-! ### 1. Ground-set cardinality independence -/

section GroundSetIndependence

private lemma isOpen_induced_equiv_iff {A B : Type*} (e : A ≃ B) (t : TopologicalSpace B)
    (U : Set A) : @IsOpen A (TopologicalSpace.induced e t) U ↔ @IsOpen B t (e.symm ⁻¹' U) := by
  rw [isOpen_induced_iff]
  refine ⟨fun ⟨V, hV, hpre⟩ ↦ ?_, fun hU ↦ ⟨e.symm ⁻¹' U, hU, by ext a; simp⟩⟩
  rwa [← hpre, show e.symm ⁻¹' (e ⁻¹' V) = V by ext b; simp]

private def inducedHomeomorph {A B : Type*} (e : A ≃ B) (t : TopologicalSpace B) :
    @Homeomorph A B (TopologicalSpace.induced e t) t := by
  let _ := TopologicalSpace.induced e t
  exact { toEquiv := e
          continuous_toFun := continuous_def.mpr fun V hV ↦ (isOpen_induced_equiv_iff e t _).mpr
            ((show e.symm ⁻¹' (e ⁻¹' V) = V by ext b; simp).symm ▸ hV)
          continuous_invFun := continuous_def.mpr fun U ↦ (isOpen_induced_equiv_iff e t U).mp }

private lemma t0Space_induced_equiv_iff {A B : Type*} (e : A ≃ B) (t : TopologicalSpace B) :
    @T0Space A (TopologicalSpace.induced e t) ↔ @T0Space B t := by
  let _ := t
  let _ := TopologicalSpace.induced e t
  let h := inducedHomeomorph e t
  exact ⟨fun hA ↦ by have := hA; exact h.t0Space,
    fun hB ↦ by have := hB; exact h.symm.t0Space⟩

private def topologicalSpaceCongr {A B : Type*} (e : A ≃ B) :
    TopologicalSpace A ≃ TopologicalSpace B where
  toFun t := TopologicalSpace.induced e.symm t
  invFun s := TopologicalSpace.induced e s
  left_inv t := by
    dsimp only; rw [induced_compose, show e.symm ∘ e = _root_.id from funext e.symm_apply_apply,
      induced_id]
  right_inv s := by
    dsimp only; rw [induced_compose, show e ∘ e.symm = _root_.id from funext e.apply_symm_apply,
      induced_id]

private def t0TopologicalSpaceCongr {A B : Type*} (e : A ≃ B) :
    {t : TopologicalSpace A // @T0Space A t} ≃ {s : TopologicalSpace B // @T0Space B s} where
  toFun t := ⟨TopologicalSpace.induced e.symm t.1,
    (t0Space_induced_equiv_iff e.symm t.1).mpr t.2⟩
  invFun s := ⟨TopologicalSpace.induced e s.1,
    (t0Space_induced_equiv_iff e s.1).mpr s.2⟩
  left_inv t := Subtype.ext ((topologicalSpaceCongr e).left_inv t.1)
  right_inv s := Subtype.ext ((topologicalSpaceCongr e).right_inv s.1)

private def t0TopologyOnEquiv {α : Type*} {E : Set α} (hE : E.Finite) :
    {τ : Set (Set α) // IsT0TopologyOn E τ} ≃ {t : TopologicalSpace ↥E // @T0Space ↥E t} where
  toFun τ := ⟨τ.2.isFiniteTopologyOn.toTopologicalSpace,
    (isT0TopologyOn_iff_t0Space τ.2.isFiniteTopologyOn).mp τ.2⟩
  invFun t := ⟨opensOnGround E t.1, (isT0TopologyOn_opensOnGround_iff hE t.1).mpr t.2⟩
  left_inv τ := Subtype.ext (opensOnGround_toTopologicalSpace τ.2.isFiniteTopologyOn)
  right_inv t := Subtype.ext (toTopologicalSpace_opensOnGround hE t.1)

/-- For any finite ground set `E : Set α`, the number of finite ground-set topologies on `E` equals
`labeledTopologyCount E.ncard`. -/
theorem card_isFiniteTopologyOn_eq {α : Type*} {E : Set α} (hE : E.Finite) :
    Nat.card {τ : Set (Set α) // IsFiniteTopologyOn E τ} = labeledTopologyCount E.ncard := by
  have : Finite ↥E := hE.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥E
  have hn : E.ncard = n := by
    rw [← Nat.card_coe_set_eq E, Nat.card_congr e, Nat.card_fin]
  rw [hn, labeledTopologyCount_def,
    Nat.card_congr ((finiteTopologyOnEquiv hE).trans (topologicalSpaceCongr e))]

/-- For any finite ground set `E : Set α`, the number of finite $T_0$ ground-set topologies on `E`
equals `labeledT0TopologyCount E.ncard`. -/
theorem card_isT0TopologyOn_eq {α : Type*} {E : Set α} (hE : E.Finite) :
    Nat.card {τ : Set (Set α) // IsT0TopologyOn E τ} = labeledT0TopologyCount E.ncard := by
  have : Finite ↥E := hE.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥E
  have hn : E.ncard = n := by
    rw [← Nat.card_coe_set_eq E, Nat.card_congr e, Nat.card_fin]
  rw [hn, labeledT0TopologyCount_def,
    Nat.card_congr ((t0TopologyOnEquiv hE).trans (t0TopologicalSpaceCongr e))]

end GroundSetIndependence

/-! ### 2. Exact OEIS evaluations (`n = 0, 1, 2`) and exponential growth lower bounds -/

section SmallCountsAndGrowth

private lemma subsingleton_topologicalSpace (X : Type*) [Subsingleton X] :
    Subsingleton (TopologicalSpace X) :=
  ⟨fun t₁ t₂ ↦ TopologicalSpace.ext_iff.mpr fun U ↦ by
    rcases Set.eq_empty_or_nonempty U with rfl | ⟨x, hx⟩
    · exact ⟨fun _ ↦ @isOpen_empty X t₂, fun _ ↦ @isOpen_empty X t₁⟩
    · have hU : U = Set.univ := Set.ext fun y ↦ iff_of_true (Subsingleton.elim x y ▸ hx) trivial
      rw [hU]
      exact ⟨fun _ ↦ @isOpen_univ X t₂, fun _ ↦ @isOpen_univ X t₁⟩⟩

private lemma card_eq_one_of_subsingleton {α : Type*} [Nonempty α] [Subsingleton α] :
    Nat.card α = 1 := by
  let _ : Unique α := uniqueOfSubsingleton (Classical.arbitrary α)
  exact Nat.card_unique

private lemma subsingleton_unlabeledTopology (n : ℕ) [Subsingleton (Fin n)] :
    Subsingleton (UnlabeledTopology n) :=
  ⟨fun q₁ q₂ ↦ by
    have := subsingleton_topologicalSpace (Fin n)
    induction q₁ using UnlabeledTopology.ind with | _ t₁ => ?_
    induction q₂ using UnlabeledTopology.ind with | _ t₂ => ?_
    exact congrArg UnlabeledTopology.mk (Subsingleton.elim t₁ t₂)⟩

private lemma subsingleton_unlabeledT0Topology (n : ℕ) [Subsingleton (Fin n)] :
    Subsingleton (UnlabeledT0Topology n) :=
  ⟨fun q₁ q₂ ↦ by
    have := subsingleton_topologicalSpace (Fin n)
    induction q₁ using UnlabeledT0Topology.ind with | _ t₁ => ?_
    induction q₂ using UnlabeledT0Topology.ind with | _ t₂ => ?_
    exact congrArg UnlabeledT0Topology.mk (Subsingleton.elim t₁ t₂)⟩

private lemma labeledTopologyCount_of_subsingleton (n : ℕ) [Subsingleton (Fin n)] :
    labeledTopologyCount n = 1 := by
  have := subsingleton_topologicalSpace (Fin n); have : Nonempty (TopologicalSpace (Fin n)) := ⟨⊥⟩
  rw [labeledTopologyCount_def]; exact card_eq_one_of_subsingleton

@[simp] theorem labeledTopologyCount_zero : labeledTopologyCount 0 = 1 :=
  labeledTopologyCount_of_subsingleton 0
@[simp] theorem labeledTopologyCount_one : labeledTopologyCount 1 = 1 :=
  labeledTopologyCount_of_subsingleton 1

@[simp] theorem unlabeledTopologyCount_zero : unlabeledTopologyCount 0 = 1 := by
  have := subsingleton_unlabeledTopology 0
  rw [unlabeledTopologyCount_def]; exact card_eq_one_of_subsingleton
@[simp] theorem unlabeledTopologyCount_one : unlabeledTopologyCount 1 = 1 := by
  have := subsingleton_unlabeledTopology 1
  rw [unlabeledTopologyCount_def]; exact card_eq_one_of_subsingleton

@[simp] theorem labeledT0TopologyCount_zero : labeledT0TopologyCount 0 = 1 := by
  have := subsingleton_topologicalSpace (Fin 0)
  rw [labeledT0TopologyCount_def]; exact card_eq_one_of_subsingleton
@[simp] theorem labeledT0TopologyCount_one : labeledT0TopologyCount 1 = 1 := by
  have := subsingleton_topologicalSpace (Fin 1)
  rw [labeledT0TopologyCount_def]; exact card_eq_one_of_subsingleton

@[simp] theorem unlabeledT0TopologyCount_zero : unlabeledT0TopologyCount 0 = 1 := by
  have := subsingleton_unlabeledT0Topology 0
  rw [unlabeledT0TopologyCount_def]; exact card_eq_one_of_subsingleton
@[simp] theorem unlabeledT0TopologyCount_one : unlabeledT0TopologyCount 1 = 1 := by
  have := subsingleton_unlabeledT0Topology 1
  rw [unlabeledT0TopologyCount_def]; exact card_eq_one_of_subsingleton

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr rfl | ⟨k + 2, hk⟩ => omega

private def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun | false => 0 | true => 1
  invFun | ⟨0, _⟩ => false | ⟨1, _⟩ => true | ⟨k + 2, hk⟩ => by omega
  left_inv b := by cases b <;> rfl
  right_inv := by rintro ⟨k, hk⟩; match k with | 0 | 1 => rfl | m + 2 => omega

private lemma nat_card_bool : Nat.card Bool = 2 := by
  rw [Nat.card_congr boolEquivFinTwo, Nat.card_fin]

@[instance_reducible]
private def finTwoTopology (b : Bool × Bool) : TopologicalSpace (Fin 2) where
  IsOpen U := ((0 : Fin 2) ∈ U → (1 : Fin 2) ∉ U → b.1 = true) ∧
    ((1 : Fin 2) ∈ U → (0 : Fin 2) ∉ U → b.2 = true)
  isOpen_univ := ⟨fun _ h ↦ (h (Set.mem_univ _)).elim, fun _ h ↦ (h (Set.mem_univ _)).elim⟩
  isOpen_inter _ _ hU hV :=
    ⟨fun h0 h1 ↦ (not_and_or.mp h1).elim (hU.1 h0.1) (hV.1 h0.2),
     fun h1 h0 ↦ (not_and_or.mp h0).elim (hU.2 h1.1) (hV.2 h1.2)⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨U, hUS, h0U⟩ h1S ↦ (hS U hUS).1 h0U fun h1U ↦ h1S ⟨U, hUS, h1U⟩,
     fun ⟨U, hUS, h1U⟩ h0S ↦ (hS U hUS).2 h1U fun h0U ↦ h0S ⟨U, hUS, h0U⟩⟩

private lemma isOpen_finTwoTopology_singleton_zero (b : Bool × Bool) :
    @IsOpen (Fin 2) (finTwoTopology b) {(0 : Fin 2)} ↔ b.1 = true :=
  ⟨fun h ↦ h.1 (Set.mem_singleton 0) (by decide),
    fun hb ↦ ⟨fun _ _ ↦ hb, fun h1 _ ↦ absurd (Set.mem_singleton_iff.mp h1) (by decide)⟩⟩

private lemma isOpen_finTwoTopology_singleton_one (b : Bool × Bool) :
    @IsOpen (Fin 2) (finTwoTopology b) {(1 : Fin 2)} ↔ b.2 = true :=
  ⟨fun h ↦ h.2 (Set.mem_singleton 1) (by decide),
    fun hb ↦ ⟨fun h0 _ ↦ absurd (Set.mem_singleton_iff.mp h0) (by decide), fun _ _ ↦ hb⟩⟩

private noncomputable def finTwoTopologyEquiv : TopologicalSpace (Fin 2) ≃ Bool × Bool := by
  classical
  refine
    { toFun := fun t ↦ (decide (@IsOpen (Fin 2) t {0}), decide (@IsOpen (Fin 2) t {1}))
      invFun := finTwoTopology
      left_inv := fun t ↦ TopologicalSpace.ext_iff.mpr fun U ↦ ?_
      right_inv := fun ⟨b₀, b₁⟩ ↦ by
        ext <;> simp [isOpen_finTwoTopology_singleton_zero, isOpen_finTwoTopology_singleton_one] }
  by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
  · rw [show U = Set.univ from Set.ext fun x ↦
      iff_of_true ((fin_two_eq_zero_or_one x).elim (· ▸ h0) (· ▸ h1)) trivial]
    exact iff_of_true (@isOpen_univ (Fin 2) (finTwoTopology _)) (@isOpen_univ (Fin 2) t)
  · rw [show U = {0} from Set.ext fun x ↦ by
      rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [h0, h1]]
    simp [isOpen_finTwoTopology_singleton_zero]
  · rw [show U = {1} from Set.ext fun x ↦ by
      rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [h0, h1]]
    simp [isOpen_finTwoTopology_singleton_one]
  · rw [show U = ∅ from Set.ext fun x ↦ by
      rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [h0, h1]]
    exact iff_of_true (@isOpen_empty (Fin 2) (finTwoTopology _)) (@isOpen_empty (Fin 2) t)

@[simp] theorem labeledTopologyCount_two : labeledTopologyCount 2 = 4 := by
  rw [labeledTopologyCount_def, Nat.card_congr finTwoTopologyEquiv, Nat.card_prod, nat_card_bool]

private lemma xor_mem_singleton_fin_two (a : Fin 2) {x y : Fin 2} (hxy : x ≠ y) :
    Xor (x ∈ ({a} : Set (Fin 2))) (y ∈ ({a} : Set (Fin 2))) := by
  rcases fin_two_eq_zero_or_one a with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one x with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one y with rfl | rfl
  any_goals exact (hxy rfl).elim
  · exact Or.inl ⟨Set.mem_singleton 0, by decide⟩
  · exact Or.inr ⟨Set.mem_singleton 0, by decide⟩
  · exact Or.inr ⟨Set.mem_singleton 1, by decide⟩
  · exact Or.inl ⟨Set.mem_singleton 1, by decide⟩

private lemma t0Space_finTwoTopology_iff (b : Bool × Bool) :
    @T0Space (Fin 2) (finTwoTopology b) ↔ b ≠ (false, false) := by
  let _ := finTwoTopology b
  rw [t0Space_iff_exists_isOpen_xor_mem]
  rcases b with ⟨b₀, b₁⟩
  cases b₀ <;> cases b₁
  · refine ⟨fun hPair ↦ ?_, fun hne ↦ (hne rfl).elim⟩
    obtain ⟨U, hU, hxor⟩ := hPair (by decide : (0 : Fin 2) ≠ 1)
    rcases hxor with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact (Bool.false_ne_true (hU.1 h0 h1)).elim
    · exact (Bool.false_ne_true (hU.2 h1 h0)).elim
  · exact ⟨fun _ ↦ by decide, fun _ _ _ hxy ↦
      ⟨{1}, (isOpen_finTwoTopology_singleton_one _).mpr rfl, xor_mem_singleton_fin_two 1 hxy⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ _ _ hxy ↦
      ⟨{0}, (isOpen_finTwoTopology_singleton_zero _).mpr rfl, xor_mem_singleton_fin_two 0 hxy⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ _ _ hxy ↦
      ⟨{0}, (isOpen_finTwoTopology_singleton_zero _).mpr rfl, xor_mem_singleton_fin_two 0 hxy⟩⟩

private def boolPairNeFalseEquivFinThree :
    {b : Bool × Bool // b ≠ (false, false)} ≃ Fin 3 where
  toFun
    | ⟨(false, true), _⟩ => 0 | ⟨(true, false), _⟩ => 1 | ⟨(true, true), _⟩ => 2
    | ⟨(false, false), h⟩ => (h rfl).elim
  invFun
    | ⟨0, _⟩ => ⟨(false, true), by decide⟩ | ⟨1, _⟩ => ⟨(true, false), by decide⟩
    | ⟨2, _⟩ => ⟨(true, true), by decide⟩ | ⟨k + 3, hk⟩ => by omega
  left_inv := by rintro ⟨⟨b₀, b₁⟩, h⟩; cases b₀ <;> cases b₁ <;> first | rfl | exact (h rfl).elim
  right_inv := by rintro ⟨k, hk⟩; match k with | 0 | 1 | 2 => rfl | m + 3 => omega

@[simp] theorem labeledT0TopologyCount_two : labeledT0TopologyCount 2 = 3 := by
  have heq : {t : TopologicalSpace (Fin 2) // @T0Space (Fin 2) t} ≃
      {b : Bool × Bool // b ≠ (false, false)} :=
    { toFun := fun t ↦ ⟨finTwoTopologyEquiv t.1, by
        have ht : finTwoTopology (finTwoTopologyEquiv t.1) = t.1 :=
          finTwoTopologyEquiv.left_inv t.1
        exact (t0Space_finTwoTopology_iff _).mp (ht.symm ▸ t.2)⟩
      invFun := fun b ↦ ⟨finTwoTopology b.1, (t0Space_finTwoTopology_iff b.1).mpr b.2⟩
      left_inv := fun t ↦ Subtype.ext (finTwoTopologyEquiv.left_inv t.1)
      right_inv := fun b ↦ Subtype.ext (finTwoTopologyEquiv.right_inv b.1) }
  rw [labeledT0TopologyCount_def, Nat.card_congr (heq.trans boolPairNeFalseEquivFinThree),
    Nat.card_fin]

private lemma nonempty_homeomorph_sierpinski_swap :
    Nonempty (@Homeomorph (Fin 2) (Fin 2)
      (finTwoTopology (true, false)) (finTwoTopology (false, true))) := by
  refine ⟨@Homeomorph.mk (Fin 2) (Fin 2)
    (finTwoTopology (true, false)) (finTwoTopology (false, true))
    (Equiv.swap (0 : Fin 2) (1 : Fin 2))
    (@continuous_def (Fin 2) (Fin 2)
      (finTwoTopology (true, false)) (finTwoTopology (false, true)) _ |>.mpr fun U hU ↦
      ⟨fun _ _ ↦ rfl, fun h1 h0 ↦ hU.1 (by simpa using h1) (by simpa using h0)⟩)
    (@continuous_def (Fin 2) (Fin 2)
      (finTwoTopology (false, true)) (finTwoTopology (true, false)) _ |>.mpr fun U hU ↦
      ⟨fun h0 h1 ↦ hU.2 (by simpa using h0) (by simpa using h1), fun _ _ ↦ rfl⟩)⟩

private lemma equiv_fin_two_cases (e : Fin 2 ≃ Fin 2) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  rcases fin_two_eq_zero_or_one (e 0) with h0 | h0 <;>
    rcases fin_two_eq_zero_or_one (e 1) with h1 | h1
  · exact absurd (e.injective (h0.trans h1.symm)) (by decide)
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (e.injective (h0.trans h1.symm)) (by decide)

private noncomputable def openSingletonBit {X : Type*} (t : TopologicalSpace X) (x : X) : ℕ := by
  classical
  exact if @IsOpen X t {x} then 1 else 0

private lemma openSingletonBit_le_one {X : Type*} (t : TopologicalSpace X) (x : X) :
    openSingletonBit t x ≤ 1 := by
  classical simp only [openSingletonBit]; split_ifs <;> omega

private lemma openSingletonBit_congr {X Y : Type*} {t₁ : TopologicalSpace X}
    {t₂ : TopologicalSpace Y} {x : X} {y : Y}
    (h : @IsOpen X t₁ {x} ↔ @IsOpen Y t₂ {y}) :
    openSingletonBit t₁ x = openSingletonBit t₂ y := by
  classical simp only [openSingletonBit]; split_ifs <;> tauto

private lemma openSingletonBit_eq_of_homeomorph {X Y : Type*} [t₁ : TopologicalSpace X]
    [t₂ : TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    openSingletonBit t₁ x = openSingletonBit t₂ (e.toEquiv x) :=
  openSingletonBit_congr (by
    have himg : e '' ({x} : Set X) = {e.toEquiv x} := Set.image_singleton
    rw [← himg]; exact e.isOpen_image.symm)

private noncomputable def finTwoSingletonCount (t : TopologicalSpace (Fin 2)) : Fin 3 :=
  ⟨openSingletonBit t 0 + openSingletonBit t 1, by
    have := openSingletonBit_le_one t 0; have := openSingletonBit_le_one t 1; omega⟩

private lemma finTwoSingletonCount_finTwoTopology (b₀ b₁ : Bool) :
    finTwoSingletonCount (finTwoTopology (b₀, b₁)) =
      ⟨(if b₀ = true then 1 else 0) + (if b₁ = true then 1 else 0), by split_ifs <;> omega⟩ := by
  apply Fin.ext
  simp [finTwoSingletonCount, openSingletonBit, isOpen_finTwoTopology_singleton_zero,
    isOpen_finTwoTopology_singleton_one]

private lemma finTwoSingletonCount_eq_of_homeomorph {t₁ t₂ : TopologicalSpace (Fin 2)}
    (h : Nonempty (@Homeomorph (Fin 2) (Fin 2) t₁ t₂)) :
    finTwoSingletonCount t₁ = finTwoSingletonCount t₂ := by
  rcases h with ⟨e⟩
  let f : Fin 2 ≃ Fin 2 := @Homeomorph.toEquiv (Fin 2) (Fin 2) t₁ t₂ e
  have hbit : ∀ x : Fin 2, openSingletonBit t₁ x = openSingletonBit t₂ (f x) :=
    @openSingletonBit_eq_of_homeomorph (Fin 2) (Fin 2) t₁ t₂ e
  apply Fin.ext
  change openSingletonBit t₁ 0 + openSingletonBit t₁ 1 =
    openSingletonBit t₂ 0 + openSingletonBit t₂ 1
  rw [hbit 0, hbit 1]
  rcases equiv_fin_two_cases f with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  omega

private noncomputable def unlabeledTopologyTwoEquiv : UnlabeledTopology 2 ≃ Fin 3 where
  toFun := UnlabeledTopology.lift finTwoSingletonCount fun _ _ ↦
    finTwoSingletonCount_eq_of_homeomorph
  invFun
    | ⟨0, _⟩ => UnlabeledTopology.mk (finTwoTopology (false, false))
    | ⟨1, _⟩ => UnlabeledTopology.mk (finTwoTopology (true, false))
    | ⟨2, _⟩ => UnlabeledTopology.mk (finTwoTopology (true, true))
    | ⟨k + 3, hk⟩ => by omega
  left_inv := UnlabeledTopology.ind fun t ↦ by
    obtain ⟨⟨b₀, b₁⟩, hbt⟩ := finTwoTopologyEquiv.symm.surjective t
    have hbt' : finTwoTopology (b₀, b₁) = t := hbt; subst hbt'
    cases b₀ <;> cases b₁
    · simp [finTwoSingletonCount_finTwoTopology]
    · simp only [UnlabeledTopology.lift_mk, finTwoSingletonCount_finTwoTopology,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact UnlabeledTopology.mk_eq_mk_iff.mpr nonempty_homeomorph_sierpinski_swap
    · simp [finTwoSingletonCount_finTwoTopology]
    · simp [finTwoSingletonCount_finTwoTopology]
  right_inv := by
    rintro ⟨k, hk⟩
    match k with | 0 | 1 | 2 => simp [finTwoSingletonCount_finTwoTopology] | m + 3 => omega

@[simp] theorem unlabeledTopologyCount_two : unlabeledTopologyCount 2 = 3 := by
  rw [unlabeledTopologyCount_def, Nat.card_congr unlabeledTopologyTwoEquiv, Nat.card_fin]

private noncomputable def unlabeledT0TopologyTwoEquiv : UnlabeledT0Topology 2 ≃ Bool where
  toFun := UnlabeledT0Topology.lift (fun t ↦ decide (finTwoSingletonCount t.1 = 2))
    fun _ _ h ↦ congrArg (fun c ↦ decide (c = 2)) (finTwoSingletonCount_eq_of_homeomorph h)
  invFun
    | false => UnlabeledT0Topology.mk
        ⟨finTwoTopology (true, false), (t0Space_finTwoTopology_iff _).mpr (by decide)⟩
    | true => UnlabeledT0Topology.mk
        ⟨finTwoTopology (true, true), (t0Space_finTwoTopology_iff _).mpr (by decide)⟩
  left_inv := UnlabeledT0Topology.ind fun ⟨t, ht⟩ ↦ by
    obtain ⟨⟨b₀, b₁⟩, hbt⟩ := finTwoTopologyEquiv.symm.surjective t
    have hbt' : finTwoTopology (b₀, b₁) = t := hbt; subst hbt'
    have hne : (b₀, b₁) ≠ (false, false) := (t0Space_finTwoTopology_iff _).mp ht
    cases b₀ <;> cases b₁
    · exact (hne rfl).elim
    · have hcnt : finTwoSingletonCount (finTwoTopology (false, true)) = 1 := by
        simp [finTwoSingletonCount_finTwoTopology]
      have hdec : decide (finTwoSingletonCount (finTwoTopology (false, true)) = 2) = false := by
        rw [hcnt]; rfl
      rw [UnlabeledT0Topology.lift_mk, hdec]
      exact UnlabeledT0Topology.mk_eq_mk_iff.mpr nonempty_homeomorph_sierpinski_swap
    · simp [finTwoSingletonCount_finTwoTopology]
    · simp [finTwoSingletonCount_finTwoTopology]
  right_inv b := by cases b <;> simp [finTwoSingletonCount_finTwoTopology]

@[simp] theorem unlabeledT0TopologyCount_two : unlabeledT0TopologyCount 2 = 2 := by
  rw [unlabeledT0TopologyCount_def, Nat.card_congr unlabeledT0TopologyTwoEquiv, nat_card_bool]

/-- Recursive lower bound $3 f(n) \le f(2 + n)$ obtained by combining `unlabeledTopologyCount_two`
with super-multiplicativity of `unlabeledTopologyCount`. -/
theorem three_mul_unlabeledTopologyCount_le (n : ℕ) :
    3 * unlabeledTopologyCount n ≤ unlabeledTopologyCount (2 + n) := by
  have h := unlabeledTopologyCount_mul_le 2 n
  rwa [unlabeledTopologyCount_two] at h

/-- Recursive lower bound $3 f(n - 2) \le f(n)$ for all `2 ≤ n`. -/
theorem three_mul_unlabeledTopologyCount_sub_two_le {n : ℕ} (hn : 2 ≤ n) :
    3 * unlabeledTopologyCount (n - 2) ≤ unlabeledTopologyCount n := by
  have h := three_mul_unlabeledTopologyCount_le (n - 2)
  rwa [show 2 + (n - 2) = n by omega] at h

/-- Exponential lower bound $3^k \le f(2k)$ on the number of unlabeled topologies on `2 * k`
points. -/
theorem three_pow_le_unlabeledTopologyCount_two_mul (k : ℕ) :
    3 ^ k ≤ unlabeledTopologyCount (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [Nat.pow_succ', hmul]
    exact (Nat.mul_le_mul_left 3 ih).trans (three_mul_unlabeledTopologyCount_le (2 * k))

/-- Exponential lower bound $2^k \le f_0(2k)$ on the number of unlabeled $T_0$ topologies on `2 * k`
points. -/
theorem two_pow_le_unlabeledT0TopologyCount_two_mul (k : ℕ) :
    2 ^ k ≤ unlabeledT0TopologyCount (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 * (k + 1) = 2 + 2 * k := by omega
    have hstep : 2 * unlabeledT0TopologyCount (2 * k) ≤ unlabeledT0TopologyCount (2 + 2 * k) := by
      have h := unlabeledT0TopologyCount_mul_le 2 (2 * k)
      rwa [unlabeledT0TopologyCount_two] at h
    rw [Nat.pow_succ', hmul]
    exact (Nat.mul_le_mul_left 2 ih).trans hstep

/-- Concrete super-multiplicative lower bound $9 \le f(4)$ on four points. -/
theorem nine_le_unlabeledTopologyCount_four : 9 ≤ unlabeledTopologyCount 4 := by
  simpa using three_pow_le_unlabeledTopologyCount_two_mul 2

/-- Concrete super-multiplicative lower bound $4 \le f_0(4)$ on four points. -/
theorem four_le_unlabeledT0TopologyCount_four : 4 ≤ unlabeledT0TopologyCount 4 := by
  simpa using two_pow_le_unlabeledT0TopologyCount_two_mul 2

end SmallCountsAndGrowth

/-! ### 3. Finite $T_0$ topologies and finite posets -/

section FinitePosets

/-- Upper-set (Alexandroff) topology associated with a partial order `p` on `X`, whose open sets
are the upward-closed subsets of `(X, p)`. -/
@[instance_reducible]
def upperSetTopology {X : Type*} (p : PartialOrder X) : TopologicalSpace X where
  IsOpen U := ∀ ⦃a b : X⦄, p.le a b → a ∈ U → b ∈ U
  isOpen_univ _ _ _ _ := Set.mem_univ _
  isOpen_inter _ _ hU hV _ _ hab ha := ⟨hU hab ha.1, hV hab ha.2⟩
  isOpen_sUnion _ hS _ _ hab := fun ⟨U, hUS, haU⟩ ↦ ⟨U, hUS, hS U hUS hab haU⟩

@[simp] theorem isOpen_upperSetTopology_iff {X : Type*} (p : PartialOrder X) (U : Set X) :
    @IsOpen X (upperSetTopology p) U ↔ ∀ ⦃a b : X⦄, p.le a b → a ∈ U → b ∈ U := Iff.rfl

/-- The upper-set topology of any partial order is $T_0$. -/
theorem t0Space_upperSetTopology {X : Type*} (p : PartialOrder X) :
    @T0Space X (upperSetTopology p) := by
  let _ := upperSetTopology p
  rw [t0Space_iff_exists_isOpen_xor_mem]
  intro x y hxy
  by_cases hle : p.le x y
  · have hyx : ¬ p.le y x := fun hyx ↦ hxy (p.le_antisymm x y hle hyx)
    refine ⟨{z | p.le y z}, fun _ _ hab ha ↦ p.le_trans y _ _ ha hab, Or.inr ⟨p.le_refl y, hyx⟩⟩
  · refine ⟨{z | p.le x z}, fun _ _ hab ha ↦ p.le_trans x _ _ ha hab, Or.inl ⟨p.le_refl x, hle⟩⟩

private lemma specializationOrder_le_iff {X : Type*} (t : TopologicalSpace X) (ht : @T0Space X t)
    (x y : X) :
    (@specializationOrder X t ht).le x y ↔ ∀ U : Set X, @IsOpen X t U → x ∈ U → y ∈ U := by
  let _ := t
  change y ⤳ x ↔ _
  exact specializes_iff_forall_open

/-- Recovering the partial order `p` as the specialization order of `upperSetTopology p`. -/
theorem specializationOrder_upperSetTopology {X : Type*} (p : PartialOrder X) :
    @specializationOrder X (upperSetTopology p) (t0Space_upperSetTopology p) = p := by
  refine PartialOrder.ext fun x y ↦ ?_
  rw [specializationOrder_le_iff]
  refine ⟨fun h ↦ h {z | p.le x z} (fun _ _ hab ha ↦ p.le_trans x _ _ ha hab) (p.le_refl x),
    fun hxy U hU hxU ↦ (isOpen_upperSetTopology_iff p U).mp hU hxy hxU⟩

/-- On a finite type `X`, every $T_0$ topology equals the upper-set topology of its specialization
order. -/
theorem upperSetTopology_specializationOrder {X : Type*} [Finite X]
    (t : TopologicalSpace X) (ht : @T0Space X t) :
    upperSetTopology (@specializationOrder X t ht) = t := by
  let _ := t
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [isOpen_upperSetTopology_iff]
  refine ⟨fun hUp ↦ ?_, fun hU a b hab ha ↦ (specializationOrder_le_iff t ht a b).mp hab U hU ha⟩
  have hUeq : U = ⋃ a ∈ U, ⋂₀ {V : Set X | @IsOpen X t V ∧ a ∈ V} := by
    ext b
    simp only [Set.mem_iUnion, Set.mem_sInter, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hb ↦ ⟨b, hb, fun _ hV ↦ hV.2⟩, fun ⟨a, haU, hb⟩ ↦ ?_⟩
    exact hUp ((specializationOrder_le_iff t ht a b).mpr fun V hV haV ↦ hb V ⟨hV, haV⟩) haU
  rw [hUeq]
  exact isOpen_biUnion fun a _ ↦
    (Set.toFinite _).isOpen_sInter fun _ hV ↦ hV.1

/-- Canonical bijection between $T_0$ topologies on a finite carrier `X` and partial orders on
`X`. -/
def t0TopologyEquivPartialOrder (X : Type*) [Finite X] :
    {t : TopologicalSpace X // @T0Space X t} ≃ PartialOrder X where
  toFun t := @specializationOrder X t.1 t.2
  invFun p := ⟨upperSetTopology p, t0Space_upperSetTopology p⟩
  left_inv t := Subtype.ext (upperSetTopology_specializationOrder t.1 t.2)
  right_inv p := specializationOrder_upperSetTopology p

@[simp] theorem t0TopologyEquivPartialOrder_apply {X : Type*} [Finite X]
    (t : {t : TopologicalSpace X // @T0Space X t}) :
    t0TopologyEquivPartialOrder X t = @specializationOrder X t.1 t.2 := by rfl

@[simp] theorem t0TopologyEquivPartialOrder_symm_apply {X : Type*} [Finite X]
    (p : PartialOrder X) :
    (t0TopologyEquivPartialOrder X).symm p = ⟨upperSetTopology p, t0Space_upperSetTopology p⟩ := by
  rfl

/-- On a finite carrier `X`, there are only finitely many `PartialOrder X` structures. -/
scoped instance instFinitePartialOrder {X : Type*} [Finite X] : Finite (PartialOrder X) :=
  Finite.of_equiv _ (t0TopologyEquivPartialOrder X)

private def homeomorphToOrderIso {X : Type*} (t₁ t₂ : {t : TopologicalSpace X // @T0Space X t})
    (h : @Homeomorph X X t₁.1 t₂.1) :
    @OrderIso X X (@specializationOrder X t₁.1 t₁.2).toLE
      (@specializationOrder X t₂.1 t₂.2).toLE where
  toEquiv := @Homeomorph.toEquiv X X t₁.1 t₂.1 h
  map_rel_iff' {a b} := by
    let f : X ≃ X := @Homeomorph.toEquiv X X t₁.1 t₂.1 h
    change (@specializationOrder X t₂.1 t₂.2).le (f a) (f b) ↔
      (@specializationOrder X t₁.1 t₁.2).le a b
    rw [specializationOrder_le_iff, specializationOrder_le_iff]
    refine ⟨fun h₂ U hU haU ↦ ?_, fun h₁ V hV hha ↦ ?_⟩
    · have himg : @IsOpen X t₂.1 (f '' U) :=
        (@Homeomorph.isOpen_image X X t₁.1 t₂.1 h U).mpr hU
      have hhb : f b ∈ f '' U := h₂ (f '' U) himg ⟨a, haU, rfl⟩
      rcases hhb with ⟨c, hcU, hcb⟩
      exact f.injective hcb ▸ hcU
    · have hpre : @IsOpen X t₁.1 (f ⁻¹' V) :=
        @IsOpen.preimage X X t₁.1 t₂.1 f (@Homeomorph.continuous X X t₁.1 t₂.1 h) V hV
      exact h₁ (f ⁻¹' V) hpre hha

private def orderIsoToUpperSetHomeomorph {X : Type*} (p₁ p₂ : PartialOrder X)
    (e : @OrderIso X X p₁.toLE p₂.toLE) :
    @Homeomorph X X (upperSetTopology p₁) (upperSetTopology p₂) :=
  @Homeomorph.mk X X (upperSetTopology p₁) (upperSetTopology p₂) e.toEquiv
    ((@continuous_def X X (upperSetTopology p₁) (upperSetTopology p₂) e.toEquiv).mpr
      fun V hV ↦ by
        rw [isOpen_upperSetTopology_iff] at hV ⊢
        intro a b hab ha
        exact hV (e.map_rel_iff'.mpr hab) ha)
    ((@continuous_def X X (upperSetTopology p₂) (upperSetTopology p₁) e.toEquiv.symm).mpr
      fun U hU ↦ by
        rw [isOpen_upperSetTopology_iff] at hU ⊢
        intro a b hab ha
        have hab' : p₁.le (e.toEquiv.symm a) (e.toEquiv.symm b) := by
          rw [← e.map_rel_iff', e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
          exact hab
        exact hU hab' ha)

/-- Two $T_0$ topologies on a finite carrier `X` are homeomorphic if and only if their
specialization partial orders are order-isomorphic. -/
theorem nonempty_homeomorph_iff_nonempty_orderIso {X : Type*} [Finite X]
    (t₁ t₂ : {t : TopologicalSpace X // @T0Space X t}) :
    Nonempty (@Homeomorph X X t₁.1 t₂.1) ↔
      Nonempty (@OrderIso X X (@specializationOrder X t₁.1 t₁.2).toLE
        (@specializationOrder X t₂.1 t₂.2).toLE) := by
  refine ⟨fun ⟨h⟩ ↦ ⟨homeomorphToOrderIso t₁ t₂ h⟩, fun ⟨e⟩ ↦ ?_⟩
  have ht₁ : upperSetTopology (@specializationOrder X t₁.1 t₁.2) = t₁.1 :=
    upperSetTopology_specializationOrder t₁.1 t₁.2
  have ht₂ : upperSetTopology (@specializationOrder X t₂.1 t₂.2) = t₂.1 :=
    upperSetTopology_specializationOrder t₂.1 t₂.2
  rw [← ht₁, ← ht₂]
  exact ⟨orderIsoToUpperSetHomeomorph _ _ e⟩

/-- Setoid of partial orders on `X` up to order isomorphism. -/
def orderIsoSetoid (X : Type*) : Setoid (PartialOrder X) where
  r p₁ p₂ := Nonempty (@OrderIso X X p₁.toLE p₂.toLE)
  iseqv :=
    ⟨fun p ↦ ⟨@OrderIso.refl X p.toLE⟩,
     fun {p₁ p₂} ⟨e⟩ ↦ ⟨@OrderIso.symm X X p₁.toLE p₂.toLE e⟩,
     fun {p₁ p₂ p₃} ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨@OrderIso.trans X X X p₁.toLE p₂.toLE p₃.toLE e₁ e₂⟩⟩

@[simp, grind =] theorem orderIsoSetoid_rel_iff {X : Type*} {p₁ p₂ : PartialOrder X} :
    (orderIsoSetoid X).r p₁ p₂ ↔ Nonempty (@OrderIso X X p₁.toLE p₂.toLE) := Iff.rfl

/-- Isomorphism classes of finite posets on `Fin n`. -/
def UnlabeledPoset (n : ℕ) : Type := Quotient (orderIsoSetoid (Fin n))

/-- The quotient of unlabeled posets on `Fin n` is finite. -/
instance instFiniteUnlabeledPoset (n : ℕ) : Finite (UnlabeledPoset n) :=
  Quotient.finite (orderIsoSetoid (Fin n))

/-- Canonical bijection between unlabeled $T_0$ topologies and unlabeled posets on `Fin n`. -/
def unlabeledT0TopologyEquivUnlabeledPoset (n : ℕ) :
    UnlabeledT0Topology n ≃ UnlabeledPoset n where
  toFun := UnlabeledT0Topology.lift
    (fun t ↦ Quotient.mk (orderIsoSetoid (Fin n)) (t0TopologyEquivPartialOrder (Fin n) t))
    fun a b h ↦ Quotient.sound ((nonempty_homeomorph_iff_nonempty_orderIso a b).mp h)
  invFun := Quotient.lift
    (fun p ↦ UnlabeledT0Topology.mk ⟨upperSetTopology p, t0Space_upperSetTopology p⟩)
    fun p₁ p₂ ⟨e⟩ ↦ UnlabeledT0Topology.mk_eq_mk_iff.mpr ⟨orderIsoToUpperSetHomeomorph p₁ p₂ e⟩
  left_inv := UnlabeledT0Topology.ind fun t ↦ by
    change Quotient.lift _ _ (UnlabeledT0Topology.lift _ _ (UnlabeledT0Topology.mk t)) =
      UnlabeledT0Topology.mk t
    rw [UnlabeledT0Topology.lift_mk]
    change UnlabeledT0Topology.mk
        ⟨upperSetTopology (t0TopologyEquivPartialOrder (Fin n) t), _⟩ =
      UnlabeledT0Topology.mk t
    exact congrArg UnlabeledT0Topology.mk
      (Subtype.ext (by
        rw [t0TopologyEquivPartialOrder_apply]
        exact upperSetTopology_specializationOrder t.1 t.2))
  right_inv := Quotient.ind fun p ↦ by
    change UnlabeledT0Topology.lift _ _
      (UnlabeledT0Topology.mk ⟨upperSetTopology p, t0Space_upperSetTopology p⟩) =
      Quotient.mk (orderIsoSetoid (Fin n)) p
    rw [UnlabeledT0Topology.lift_mk, t0TopologyEquivPartialOrder_apply,
      specializationOrder_upperSetTopology]

/-- Number of labeled posets (partial orders) on `n` points (`Fin n`). -/
noncomputable def labeledPosetCount (n : ℕ) : ℕ := Nat.card (PartialOrder (Fin n))

theorem labeledPosetCount_def (n : ℕ) :
    labeledPosetCount n = Nat.card (PartialOrder (Fin n)) := by rfl

/-- Number of unlabeled (non-isomorphic) posets on `n` points (`Fin n`). -/
noncomputable def unlabeledPosetCount (n : ℕ) : ℕ := Nat.card (UnlabeledPoset n)

theorem unlabeledPosetCount_def (n : ℕ) :
    unlabeledPosetCount n = Nat.card (UnlabeledPoset n) := by rfl

/-- The number of labeled posets on `n` points equals $T_0(n)$. -/
theorem labeledPosetCount_eq_labeledT0TopologyCount (n : ℕ) :
    labeledPosetCount n = labeledT0TopologyCount n := by
  rw [labeledPosetCount_def, labeledT0TopologyCount_def]
  exact (Nat.card_congr (t0TopologyEquivPartialOrder (Fin n))).symm

/-- The number of non-isomorphic posets on `n` points equals $f_0(n)$. -/
theorem unlabeledPosetCount_eq_unlabeledT0TopologyCount (n : ℕ) :
    unlabeledPosetCount n = unlabeledT0TopologyCount n := by
  rw [unlabeledPosetCount_def, unlabeledT0TopologyCount_def]
  exact (Nat.card_congr (unlabeledT0TopologyEquivUnlabeledPoset n)).symm

/-- Super-multiplicative inequality for the number of non-isomorphic finite posets on `n` and `m`
points. -/
theorem unlabeledPosetCount_mul_le (n m : ℕ) :
    unlabeledPosetCount n * unlabeledPosetCount m ≤ unlabeledPosetCount (n + m) := by
  simp only [unlabeledPosetCount_eq_unlabeledT0TopologyCount]
  exact unlabeledT0TopologyCount_mul_le n m

/-- Super-multiplicative inequality for the number of labeled finite posets on `n` and `m`
points. -/
theorem labeledPosetCount_mul_le (n m : ℕ) :
    labeledPosetCount n * labeledPosetCount m ≤ labeledPosetCount (n + m) := by
  simp only [labeledPosetCount_eq_labeledT0TopologyCount]
  exact labeledT0TopologyCount_mul_le n m

end FinitePosets

end Papers.arxiv_2511_17263
