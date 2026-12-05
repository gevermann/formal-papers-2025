module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Adaricheva, A. Mata, S. Silberger, A.
   Zamojska-Dzienio, "Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and
   Beyond", arXiv:2507.22682 (v3), https://arxiv.org/abs/2507.22682, DOI:
   https://doi.org/10.46298/dmtcs.16374. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22682.Defs
public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.Combinatorics.ConvexGeometry.LatticeStructure

import Mathlib.Tactic.FinCases

/-!
# Convex Geometry Projections, `maximals ≤ cdim`, and `cdim = 2` Structure Lemmas

Section 6 of `arXiv:2507.22682v3`: `ptClosed`, `cgChain`, `cgChainPt`, `cgMeetIrred`,
`card_maximals_complSet_le_convexDim`, `otherIdx`, `HasTrivialChainIntersection`, Lemma `JI`
(6.3), Lemma `theyarecomps` (6.4, repaired), and Lemma `allfoursect6lemmas` (6.5). Standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2507_22682

open ClosureOperator

/-! ### 1. Canonical CG Projections and `maximals ≤ cdim` -/
section ProjectionsAndMaximals
variable {X : Type*}

/-- The smallest closed set `(x)` containing a point `x : X` in `c.Closeds`. -/
def ptClosed (c : ClosureOperator (Set X)) (x : X) : c.Closeds := c.toCloseds {x}
theorem ptClosed_def (c : ClosureOperator (Set X)) (x : X) :
    ptClosed c x = c.toCloseds {x} := by rfl
@[simp, grind =] theorem coe_ptClosed (c : ClosureOperator (Set X)) (x : X) :
    ((ptClosed c x : c.Closeds) : Set X) = c {x} := by rfl
@[simp, grind =] theorem ptClosed_le_iff (c : ClosureOperator (Set X)) (x : X) (A : c.Closeds) :
    ptClosed c x ≤ A ↔ x ∈ (A : Set X) :=
  ⟨fun h ↦ h (c.le_closure {x} rfl),
   fun hx ↦ (c.monotone (Set.singleton_subset_iff.mpr hx)).trans_eq A.2.closure_eq⟩
theorem ptClosed_injective {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry) :
    Function.Injective (ptClosed c) := hc.toCloseds_singleton_injective
theorem ptClosed_inj {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry) {x y : X} :
    ptClosed c x = ptClosed c y ↔ x = y := (ptClosed_injective hc).eq_iff
theorem supIrred_ptClosed [Finite X] {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry)
    (x : X) : SupIrred (ptClosed c x) := hc.supIrred_toCloseds_singleton x
theorem exists_eq_ptClosed_of_supIrred [Finite X] (c : ClosureOperator (Set X))
    {S : c.Closeds} (hS : SupIrred S) : ∃ x : X, ptClosed c x = S :=
  c.exists_eq_toCloseds_singleton_of_supIrred hS

section ChainProjections
variable {ι : Type*} (c : ClosureOperator (Set X)) (L : ι → LinearOrder X)
variable (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})

/-- The least closed set `C_i(A)` on generating chain `i` containing `A : c.Closeds`. -/
def cgChain (i : ι) (A : c.Closeds) : c.Closeds :=
  (L i).chainClosed c (Set.linearOrderLowerSetFamily_subset_closedSetFamily hL i) A.1
theorem cgChain_def (i : ι) (A : c.Closeds) : cgChain c L hL i A =
    (L i).chainClosed c (Set.linearOrderLowerSetFamily_subset_closedSetFamily hL i) A.1 := by rfl
@[simp, grind =] theorem coe_cgChain (i : ι) (A : c.Closeds) :
    ((cgChain c L hL i A : c.Closeds) : Set X) =
      {x : X | ∃ y ∈ (A : Set X), @LE.le X (L i).toLE x y} :=
  cgChain_def c L hL i A ▸ (L i).coe_chainClosed c _ A.1
@[grind =] theorem mem_cgChain_iff (i : ι) (A : c.Closeds) (x : X) :
    x ∈ (cgChain c L hL i A : Set X) ↔ ∃ y ∈ (A : Set X), @LE.le X (L i).toLE x y :=
  coe_cgChain c L hL i A ▸ Iff.rfl
theorem le_cgChain (i : ι) (A : c.Closeds) : A ≤ cgChain c L hL i A :=
  cgChain_def c L hL i A ▸ (L i).le_chainClosed c _ A
theorem cgChain_mono (i : ι) : Monotone (cgChain c L hL i) := fun _ _ hAB ↦
  cgChain_def c L hL i _ ▸ cgChain_def c L hL i _ ▸ (L i).chainClosed_mono c _ hAB
theorem cgChain_mem_linearOrderLowerSetFamily (i : ι) (A : c.Closeds) :
    ((cgChain c L hL i A : c.Closeds) : Set X) ∈ Set.linearOrderLowerSetFamily (L i) :=
  cgChain_def c L hL i A ▸ (L i).mem_linearOrderLowerSetFamily_chainClosed c _ A.1
theorem cgChain_eq_self_of_mem {i : ι} {A : c.Closeds}
    (hA : (A : Set X) ∈ Set.linearOrderLowerSetFamily (L i)) : cgChain c L hL i A = A :=
  cgChain_def c L hL i A ▸ (L i).chainClosed_eq_self_of_mem c _ hA
theorem cgChain_idempotent (i : ι) (A : c.Closeds) :
    cgChain c L hL i (cgChain c L hL i A) = cgChain c L hL i A :=
  cgChain_eq_self_of_mem c L hL (cgChain_mem_linearOrderLowerSetFamily c L hL i A)
theorem isChain_range_cgChain (i : ι) : IsChain (· ≤ ·) (Set.range (cgChain c L hL i)) :=
  fun _ ⟨_, h0⟩ _ ⟨_, h1⟩ _ ↦ h0 ▸ h1 ▸ (Set.isMonotoneClosureSpace_linearOrderLowerSetFamily
    (L i)).2.total (cgChain_mem_linearOrderLowerSetFamily c L hL i _)
    (cgChain_mem_linearOrderLowerSetFamily c L hL i _)
theorem eq_iInf_cgChain (A : c.Closeds) : A = ⨅ i : ι, cgChain c L hL i A := by
  simpa only [cgChain_def] using Closeds.eq_iInf_chainClosed hL A
theorem infIrred_mem_range_cgChain [Finite ι] {M : c.Closeds} (hM : InfIrred M) :
    ∃ i : ι, M ∈ Set.range (cgChain c L hL i) :=
  let ⟨i, hi⟩ := Closeds.infIrred_mem_linearOrder hL hM; ⟨i, M, cgChain_eq_self_of_mem c L hL hi⟩

/-- The least closed set `C_i(x)` on generating chain `i` containing point `x : X`. -/
def cgChainPt (i : ι) (x : X) : c.Closeds := cgChain c L hL i (ptClosed c x)
theorem cgChainPt_def (i : ι) (x : X) :
    cgChainPt c L hL i x = cgChain c L hL i (ptClosed c x) := by rfl
@[simp, grind =] theorem coe_cgChainPt (i : ι) (x : X) :
    ((cgChainPt c L hL i x : c.Closeds) : Set X) = {z : X | @LE.le X (L i).toLE z x} := by
  let _ := L i; ext z; rw [cgChainPt_def, mem_cgChain_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hy, hzy⟩ ↦ ?_, fun hzx ↦ ⟨x, (ptClosed_le_iff c x _).mp le_rfl, hzx⟩⟩
  obtain ⟨_, hw, hyw⟩ := Set.mem_iInter.mp ((hL {x} ▸ coe_ptClosed c x) ▸ hy) i
  exact hzy.trans (Set.mem_singleton_iff.mp hw ▸ hyw)
@[grind =] theorem mem_cgChainPt_iff (i : ι) (x z : X) :
    z ∈ (cgChainPt c L hL i x : Set X) ↔ @LE.le X (L i).toLE z x :=
  coe_cgChainPt c L hL i x ▸ Iff.rfl
private theorem mem_cgChainPt_self (i : ι) (x : X) : x ∈ (cgChainPt c L hL i x : Set X) :=
  (mem_cgChainPt_iff c L hL i x x).mpr (@le_refl X (L i).toPreorder x)
theorem ptClosed_le_cgChainPt (i : ι) (x : X) : ptClosed c x ≤ cgChainPt c L hL i x :=
  (ptClosed_le_iff c x _).mpr (mem_cgChainPt_self c L hL i x)
theorem cgChainPt_le_cgChainPt_iff (i : ι) (x y : X) :
    cgChainPt c L hL i x ≤ cgChainPt c L hL i y ↔ @LE.le X (L i).toLE x y := let _ := L i
  ⟨fun h ↦ (mem_cgChainPt_iff c L hL i y x).mp (h (mem_cgChainPt_self c L hL i x)), fun h _ hz ↦
    (mem_cgChainPt_iff c L hL i y _).mpr (((mem_cgChainPt_iff c L hL i x _).mp hz).trans h)⟩
theorem cgChainPt_lt_cgChainPt_iff (i : ι) (x y : X) :
    cgChainPt c L hL i x < cgChainPt c L hL i y ↔ @LT.lt X (L i).toLT x y := by
  rw [lt_iff_le_not_ge, @lt_iff_le_not_ge X (L i).toPreorder]; simp [cgChainPt_le_cgChainPt_iff]
theorem cgChainPt_injective (i : ι) : Function.Injective (cgChainPt c L hL i) := fun x y h ↦
  @le_antisymm X (L i).toPartialOrder x y ((cgChainPt_le_cgChainPt_iff c L hL i x y).mp h.le)
    ((cgChainPt_le_cgChainPt_iff c L hL i y x).mp h.ge)
theorem cgChainPt_inj {i : ι} {x y : X} : cgChainPt c L hL i x = cgChainPt c L hL i y ↔ x = y :=
  (cgChainPt_injective c L hL i).eq_iff
theorem cgChainPt_mem_range (i : ι) (x : X) :
    cgChainPt c L hL i x ∈ Set.range (cgChain c L hL i) := ⟨ptClosed c x, by rw [cgChainPt_def]⟩
theorem cgChainPt_covBy_iff (i : ι) (p x : X) :
    cgChainPt c L hL i p ⋖ cgChainPt c L hL i x ↔ @CovBy X (L i).toLT p x := by
  let _ := L i; let lt_iff := cgChainPt_lt_cgChainPt_iff c L hL i
  refine ⟨fun h ↦ ⟨(lt_iff p x).mp h.1, fun z h₁ h₂ ↦ h.2 ((lt_iff p z).mpr h₁)
      ((lt_iff z x).mpr h₂)⟩, fun h ↦ ⟨(lt_iff p x).mpr h.1, fun A hpA hAx ↦ ?_⟩⟩
  obtain ⟨y, hyA, hyp⟩ := Set.not_subset.mp hpA.not_ge
  have hyx : y = x := ((mem_cgChainPt_iff c L hL i x y).mp (hAx.le hyA)).lt_or_eq.resolve_left
    (h.2 (lt_of_not_ge (hyp ∘ (mem_cgChainPt_iff c L hL i p y).mpr)))
  exact hAx.not_ge fun z hz ↦ ((mem_cgChainPt_iff c L hL i x z).mp hz).lt_or_eq.elim
    (fun hlt ↦ hpA.le ((mem_cgChainPt_iff c L hL i p z).mpr (le_of_not_gt (h.2 · hlt))))
    (· ▸ hyx ▸ hyA)
theorem not_mem_cgChainPt_of_covBy {i : ι} {p x : X}
    (h : cgChainPt c L hL i p ⋖ cgChainPt c L hL i x) : x ∉ (cgChainPt c L hL i p : Set X) :=
  (mem_cgChainPt_iff c L hL i p x).not.mpr
    (@not_le_of_gt X (L i).toPreorder _ _ ((cgChainPt_lt_cgChainPt_iff c L hL i p x).mp h.lt))
theorem coe_cgChainPt_of_covBy {i : ι} {p x : X}
    (h : cgChainPt c L hL i p ⋖ cgChainPt c L hL i x) :
    ((cgChainPt c L hL i x : c.Closeds) : Set X) =
      insert x ((cgChainPt c L hL i p : c.Closeds) : Set X) := by
  let _ := L i; have hcov := (cgChainPt_covBy_iff c L hL i p x).mp h; ext z
  simp only [coe_cgChainPt, Set.mem_ofPred_eq, Set.mem_insert_iff]
  exact ⟨(·.eq_or_lt.imp id fun hlt ↦ le_of_not_gt (hcov.2 · hlt)),
    (·.elim (· ▸ le_rfl) (le_trans · hcov.le))⟩
private def cgMeetIrredSet (i : ι) (x : X) : Set c.Closeds :=
  {m | InfIrred m ∧ (m : Set X) ∈ Set.linearOrderLowerSetFamily (L i) ∧ x ∈ (m : Set X)}

/-- The least meet-irreducible element `M_i(x)` on chain `i` containing `x`, defaulting to `⊤`
when none exists (`1 = ⋀ ∅`). -/
noncomputable def cgMeetIrred (i : ι) (x : X) : c.Closeds := sInf (cgMeetIrredSet c L i x)
theorem cgMeetIrred_def (i : ι) (x : X) : cgMeetIrred c L i x = sInf {m : c.Closeds |
    InfIrred m ∧ (m : Set X) ∈ Set.linearOrderLowerSetFamily (L i) ∧ x ∈ (m : Set X)} := by rfl
theorem cgChainPt_le_cgMeetIrred (i : ι) (x : X) : cgChainPt c L hL i x ≤ cgMeetIrred c L i x :=
  (cgMeetIrred_def c L i x).symm ▸
    le_sInf fun _ ⟨_, hmL, hxm⟩ _ hz ↦ hmL hxm ((mem_cgChainPt_iff c L hL i x _).mp hz)
theorem cgMeetIrred_mem_linearOrderLowerSetFamily (i : ι) (x : X) :
    ((cgMeetIrred c L i x : c.Closeds) : Set X) ∈ Set.linearOrderLowerSetFamily (L i) := by
  have hTeq : cgMeetIrred c L i x = ⟨sInf (Subtype.val '' cgMeetIrredSet c L i x),
      c.sInf_isClosed fun Y ⟨m, _, hmY⟩ ↦ hmY ▸ m.2⟩ := le_antisymm
    (fun _ hz _ ⟨m, hm, hmY⟩ ↦ hmY ▸ sInf_le hm hz) (le_sInf fun m hm _ hz ↦ hz _ ⟨m, hm, rfl⟩)
  rw [hTeq]; rintro a b ha hba _ ⟨m, hm, rfl⟩; exact hm.2.1 (ha _ ⟨m, hm, rfl⟩) hba
theorem cgMeetIrred_eq_top_or_infIrred [Finite X] (i : ι) (x : X) :
    cgMeetIrred c L i x = ⊤ ∨ InfIrred (cgMeetIrred c L i x) := by
  by_cases hS : (cgMeetIrredSet c L i x).Nonempty
  · obtain ⟨m₀, hm₀, hm₀min⟩ := (cgMeetIrredSet c L i x).toFinite.exists_minimal hS
    exact Or.inr <| (le_antisymm (sInf_le hm₀) (le_sInf fun m hm ↦
      ((Set.isMonotoneClosureSpace_linearOrderLowerSetFamily (L i)).2.total
        hm₀.2.1 hm.2.1).elim id (hm₀min hm)) : cgMeetIrred c L i x = m₀) ▸ hm₀.1
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hS ▸ sInf_empty :
      sInf (cgMeetIrredSet c L i x) = ⊤)
theorem cgMeetIrred_le_of_infIrred {i : ι} {x : X} {m : c.Closeds} (hm : InfIrred m)
    (hmL : (m : Set X) ∈ Set.linearOrderLowerSetFamily (L i)) (hx : x ∈ (m : Set X)) :
    cgMeetIrred c L i x ≤ m := sInf_le ⟨hm, hmL, hx⟩
end ChainProjections

theorem infIrred_of_maximal_complSet_of_top_mem {L : Type*} [Lattice L] [OrderTop L]
    {S : Sublattice L} (htop : (⊤ : L) ∈ S) {m : L} (hm : Maximal (· ∈ complSet S) m) :
    InfIrred m :=
  ⟨not_isMax_iff_ne_top.mpr fun h ↦ (mem_complSet_iff S m).mp hm.prop (h ▸ htop),
   fun _ _ hab ↦ by_contra fun hne ↦
     have memS {u} (hmu : m ≤ u) (hne' : u ≠ m) : u ∈ S := by_contra fun hu ↦
       (lt_of_le_of_ne hmu hne'.symm).not_ge (hm.le_of_ge ((mem_complSet_iff S _).mpr hu) hmu)
     (mem_complSet_iff S m).mp hm.prop (hab ▸ S.inf_mem (memS (hab ▸ inf_le_left)
       (not_or.mp hne).1) (memS (hab ▸ inf_le_right) (not_or.mp hne).2))⟩
theorem isZeroOneSublattice_of_isMaximalSublattice {L : Type*} [Lattice L] [BoundedOrder L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) :
    IsZeroOneSublattice M := by
  have mem_of {b : L} (hb : ∀ a ∈ M, b ⊔ a ∈ insert b (M : Set L) ∧
      b ⊓ a ∈ insert b (M : Set L)) : b ∈ M := by_contra fun hn ↦ by
    let T := Sublattice.ofIsSublattice (insert b (M : Set L))
      ⟨by rintro x (rfl | hx) y (rfl | hy) <;> [simp; exact (hb y hy).1;
          simpa [sup_comm] using (hb x hx).1; exact Set.mem_insert_of_mem _ (M.sup_mem hx hy)],
       by rintro x (rfl | hx) y (rfl | hy) <;> [simp; exact (hb y hy).2;
          simpa [inf_comm] using (hb x hx).2; exact Set.mem_insert_of_mem _ (M.inf_mem hx hy)]⟩
    have hT := hM.eq_top_of_lt <| show M < T from
      lt_of_le_not_ge (fun _ ↦ Set.mem_insert_of_mem _) fun h ↦ hn (h (Set.mem_insert _ _))
    exact absurd (Set.ncard_le_ncard (fun x hx ↦ (Set.mem_insert_iff.mp (hT ▸ Set.mem_univ _ |>
      fun h ↦ (h : x ∈ (T : Set L)))).elim id fun hM ↦ ((mem_complSet_iff M x).mp hx hM).elim)
      (Set.finite_singleton b)) (by rw [Set.ncard_singleton]; omega)
  exact (isZeroOneSublattice_iff M).mpr
    ⟨mem_of fun _ ha ↦ ⟨by simp [ha], by simp⟩, mem_of fun _ ha ↦ ⟨by simp, by simp [ha]⟩⟩

/-- A `(0,1)`-sublattice complement of a finite convex geometry has at most `c.convexDim` maximal
elements (`maximals ≤ cdim`). -/
theorem card_maximals_complSet_le_convexDim [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) {M : Sublattice c.Closeds} (hM : IsZeroOneSublattice M) :
    Nat.card {m : c.Closeds // Maximal (· ∈ complSet M) m} ≤ c.convexDim := by
  classical
  obtain ⟨L, hL⟩ :=
    (c.hasConvexDimAtMost_iff_exists_linearOrder).mp hc.hasConvexDimAtMost_convexDim
  choose f hf using fun m : {m : c.Closeds // Maximal (· ∈ complSet M) m} ↦
    Closeds.infIrred_mem_linearOrder hL
      (infIrred_of_maximal_complSet_of_top_mem ((isZeroOneSublattice_iff M).mp hM).2 m.2)
  exact (Nat.card_fin c.convexDim) ▸ Nat.card_le_card_of_injective f fun m₁ m₂ heq ↦
    Subtype.ext <| ((Set.isMonotoneClosureSpace_linearOrderLowerSetFamily (L (f m₂))).2.total
      (heq ▸ hf m₁) (hf m₂)).elim (fun h ↦ le_antisymm h (m₁.2.le_of_ge m₂.2.prop h))
      fun h ↦ le_antisymm (m₂.2.le_of_ge m₁.2.prop h) h
theorem card_maximals_complSet_le_convexDim_of_isMaximalSublattice [Finite X]
    {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry) {M : Sublattice c.Closeds}
    (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) :
    Nat.card {m : c.Closeds // Maximal (· ∈ complSet M) m} ≤ c.convexDim :=
  card_maximals_complSet_le_convexDim hc (isZeroOneSublattice_of_isMaximalSublattice hM hcard)

/-- If a finite convex geometry `c` has a meet-semidistributive closed-set lattice `c.Closeds`,
then finite joins in `c.Closeds` coincide with set-theoretic unions. -/
theorem coe_sup_closeds_of_isMeetSemidistributive [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) [Lattice.IsMeetSemidistributive c.Closeds] (A B : c.Closeds) :
    ((A ⊔ B : c.Closeds) : Set X) = (A : Set X) ∪ (B : Set X) := by
  classical
  let _ := hc.isJoinSemidistributive_closeds
  let _ : Lattice.IsSemidistributive c.Closeds := ⟨⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.union_subset (fun _ h ↦ (le_sup_left : A ≤ A ⊔ B) h)
      (fun _ h ↦ (le_sup_right : B ≤ A ⊔ B) h))
  by_contra hnot
  obtain ⟨hxA, hxB⟩ := not_or.mp hnot
  have hle_kappa (Z : c.Closeds) (hxZ : x ∉ (Z : Set X)) :
      Z ≤ (Lattice.kappa ⟨ptClosed c x, supIrred_ptClosed hc x⟩).1 := by
    let ℱ : Set c.Closeds := {W : c.Closeds | Z ≤ W ∧ x ∉ (W : Set X)}
    obtain ⟨M', ⟨hZM', hxM'⟩, hM'max⟩ := Set.toFinite ℱ |>.exists_maximal ⟨Z, le_rfl, hxZ⟩
    have hM'inf : InfIrred M' := by
      refine ⟨not_isMax_iff.mpr ⟨⊤, lt_top_iff_ne_top.mpr fun h ↦ hxM' (h ▸ Set.mem_univ x)⟩,
        fun u v huv ↦ by_contra fun hne ↦ ?_⟩
      obtain ⟨hnu, hnv⟩ := not_or.mp hne
      have hx_mem (W : c.Closeds) (hMW : M' ≤ W) (hWne : M' ≠ W) : x ∈ (W : Set X) := by
        by_contra hnx
        exact hWne (le_antisymm hMW (hM'max ⟨hZM'.trans hMW, hnx⟩ hMW))
      have hxu := hx_mem u (huv ▸ inf_le_left) fun h ↦ hnu h.symm
      have hxv := hx_mem v (huv ▸ inf_le_right) fun h ↦ hnv h.symm
      exact hxM' (huv ▸ ⟨hxu, hxv⟩)
    have hM'cov := hM'inf.covBy_uniqueCover
    obtain ⟨y, hyM', hyuc, huc_eq⟩ := hc.exists_insert_eq_of_covBy hM'cov
    have hx_uc : x ∈ (hM'inf.uniqueCover : Set X) := by
      by_contra hnx
      exact hM'cov.lt.not_ge (hM'max ⟨hZM'.trans hM'cov.le, hnx⟩ hM'cov.le)
    have hyx : y = x := ((huc_eq ▸ hx_uc : x ∈ insert y (M' : Set X)).resolve_right hxM').symm
    let k := Lattice.kappaSigma ⟨M', hM'inf⟩
    have hk_mem := (Lattice.mem_kSigmaSet_iff _ _).mp
      (Lattice.coe_kappaSigma_mem_kSigmaSet ⟨M', hM'inf⟩)
    obtain ⟨z, hz⟩ := exists_eq_ptClosed_of_supIrred c k.2
    have hz_uc : z ∈ (hM'inf.uniqueCover : Set X) := (ptClosed_le_iff c z _).mp (hz ▸ hk_mem.1)
    have hz_M' : z ∉ (M' : Set X) := fun h ↦ hk_mem.2 (hz ▸ (ptClosed_le_iff c z _).mpr h)
    have hzx : z = x := by
      rw [huc_eq, hyx, Set.mem_insert_iff] at hz_uc
      exact hz_uc.resolve_right hz_M'
    have hk_eq : k = ⟨ptClosed c x, supIrred_ptClosed hc x⟩ :=
      Subtype.ext (hz.symm.trans (hzx ▸ rfl))
    have hM'_eq := congrArg Subtype.val ((Lattice.kappa_kappaSigma ⟨M', hM'inf⟩).symm.trans
      (congrArg Lattice.kappa hk_eq))
    exact hM'_eq ▸ hZM'
  let m := (Lattice.kappa ⟨ptClosed c x, supIrred_ptClosed hc x⟩).1
  have hle_m : A ⊔ B ≤ m := sup_le (hle_kappa A hxA) (hle_kappa B hxB)
  exact ((Lattice.mem_kSet_iff _ _).mp
    (Lattice.coe_kappa_mem_kSet ⟨ptClosed c x, supIrred_ptClosed hc x⟩)).2
    ((ptClosed_le_iff c x m).mpr (hle_m hx))

/-- Every finite convex geometry whose closed-set lattice is meet-semidistributive satisfies
distributivity `(A ⊔ B) ⊓ (A ⊔ C) ≤ A ⊔ (B ⊓ C)`. -/
theorem le_sup_inf_closeds_of_isMeetSemidistributive [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) [Lattice.IsMeetSemidistributive c.Closeds] (A B C : c.Closeds) :
    (A ⊔ B) ⊓ (A ⊔ C) ≤ A ⊔ (B ⊓ C) := fun x hx ↦ by
  have hx1 : x ∈ ((A ⊔ B : c.Closeds) : Set X) := hx.1
  have hx2 : x ∈ ((A ⊔ C : c.Closeds) : Set X) := hx.2
  rw [coe_sup_closeds_of_isMeetSemidistributive hc] at hx1 hx2
  change x ∈ ((A ⊔ (B ⊓ C) : c.Closeds) : Set X)
  rw [coe_sup_closeds_of_isMeetSemidistributive hc]
  rcases hx1 with hA | hB
  · exact Or.inl hA
  · rcases hx2 with hA | hC
    · exact Or.inl hA
    · exact Or.inr ⟨hB, hC⟩

/-- Any finite convex geometry whose closed-set lattice is meet-semidistributive is a
distributive lattice (`IsDistribLattice c.Closeds`, Section 1.1). -/
theorem isDistribLattice_closeds_of_isMeetSemidistributive [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) [Lattice.IsMeetSemidistributive c.Closeds] :
    IsDistribLattice c.Closeds :=
  ⟨le_sup_inf_closeds_of_isMeetSemidistributive hc⟩

/-- Bundled `DistribLattice c.Closeds` structure for a meet-semidistributive finite convex
geometry (Section 1.1). -/
@[instance_reducible]
noncomputable def distribLatticeClosedsOfIsMeetSemidistributive [Finite X]
    {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry)
    [Lattice.IsMeetSemidistributive c.Closeds] : DistribLattice c.Closeds :=
  (isDistribLattice_closeds_of_isMeetSemidistributive hc).toDistribLattice

end ProjectionsAndMaximals

/-! ### 2. `otherIdx` and Trivial Chain Intersection (`cdim = 2`) -/
section TrivialChainIntersection

/-- The opposite index in `Fin 2` (`0 ↦ 1`, `1 ↦ 0`). -/
def otherIdx (i : Fin 2) : Fin 2 := 1 - i
theorem otherIdx_def (i : Fin 2) : otherIdx i = 1 - i := by rfl
@[simp, grind =] theorem otherIdx_zero : otherIdx 0 = 1 := by rfl
@[simp, grind =] theorem otherIdx_one : otherIdx 1 = 0 := by rfl
@[simp] theorem otherIdx_otherIdx (i : Fin 2) : otherIdx (otherIdx i) = i := by
  fin_cases i <;> rfl
@[simp] theorem otherIdx_ne (i : Fin 2) : otherIdx i ≠ i := by fin_cases i <;> decide
theorem ne_otherIdx (i : Fin 2) : i ≠ otherIdx i := (otherIdx_ne i).symm

/-- Two generating linear orders on `X` have trivial chain intersection if their common lower sets
are only `∅` and `Set.univ`. -/
def HasTrivialChainIntersection {X : Type*} (L : Fin 2 → LinearOrder X) : Prop :=
  ∀ S : Set X, S ∈ Set.linearOrderLowerSetFamily (L 0) →
    S ∈ Set.linearOrderLowerSetFamily (L 1) → S = ∅ ∨ S = Set.univ
theorem hasTrivialChainIntersection_def {X : Type*} (L : Fin 2 → LinearOrder X) :
    HasTrivialChainIntersection L = (∀ S : Set X, S ∈ Set.linearOrderLowerSetFamily (L 0) →
      S ∈ Set.linearOrderLowerSetFamily (L 1) → S = ∅ ∨ S = Set.univ) := by rfl
@[simp] theorem hasTrivialChainIntersection_iff {X : Type*} (L : Fin 2 → LinearOrder X) :
    HasTrivialChainIntersection L ↔ ∀ S : Set X, S ∈ Set.linearOrderLowerSetFamily (L 0) →
      S ∈ Set.linearOrderLowerSetFamily (L 1) → S = ∅ ∨ S = Set.univ := by rfl
theorem HasTrivialChainIntersection.eq_empty_or_univ {X : Type*} {L : Fin 2 → LinearOrder X}
    (htriv : HasTrivialChainIntersection L) (i : Fin 2) {S : Set X}
    (h1 : S ∈ Set.linearOrderLowerSetFamily (L i))
    (h2 : S ∈ Set.linearOrderLowerSetFamily (L (otherIdx i))) : S = ∅ ∨ S = Set.univ := by
  fin_cases i <;> [exact htriv S h1 h2; exact htriv S h2 h1]
theorem hasTrivialChainIntersection_iff_closeds {X : Type*} {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y}) :
    HasTrivialChainIntersection L ↔ ∀ A : c.Closeds, A ∈ Set.range (cgChain c L hL 0) →
      A ∈ Set.range (cgChain c L hL 1) → A = ⊥ ∨ A = ⊤ :=
  ⟨fun htriv A ⟨_, h0⟩ ⟨_, h1⟩ ↦ (htriv _ (h0 ▸ cgChain_mem_linearOrderLowerSetFamily c L hL 0 _)
      (h1 ▸ cgChain_mem_linearOrderLowerSetFamily c L hL 1 _)).imp
      (fun h ↦ Subtype.ext (by simp [h, hc.closure_empty])) (fun h ↦ Subtype.ext (by simp [h])),
   fun h S h0 h1 ↦ let A : c.Closeds := ⟨S, c.mem_closedSetFamily_iff.mp
      (Set.mem_closedSetFamily_of_mem_linearOrderLowerSetFamily hL h0)⟩
    (h A ⟨A, cgChain_eq_self_of_mem c L hL h0⟩ ⟨A, cgChain_eq_self_of_mem c L hL h1⟩).imp
      (fun hb ↦ by simpa [A, hc.closure_empty] using congrArg Subtype.val hb)
      fun ht ↦ by simpa [A] using congrArg Subtype.val ht⟩

/-- Generating chains have trivial intersection iff `X` admits no nontrivial split `X₁ ⊔ X₂`
with every element of `X₁` strictly below every element of `X₂` in both linear orders. -/
theorem hasTrivialChainIntersection_iff_not_exists_split {X : Type*} (L : Fin 2 → LinearOrder X) :
    HasTrivialChainIntersection L ↔
      ¬ ∃ X₁ X₂ : Set X, X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧
        ∀ i : Fin 2, ∀ x ∈ X₁, ∀ y ∈ X₂, @LT.lt X (L i).toLT x y :=
  ⟨fun htriv ⟨X₁, X₂, h1ne, h2ne, hdisj, huniv, hlt⟩ ↦
     have hlow (i) : X₁ ∈ Set.linearOrderLowerSetFamily (L i) := fun x y hx hyx ↦
       by_contra fun hy ↦ @not_le_of_gt X (L i).toPreorder _ _ (hlt i x hx y
         ((Set.mem_union _ _ _).mp (huniv ▸ Set.mem_univ y) |>.resolve_left hy)) hyx
     (htriv X₁ (hlow 0) (hlow 1)).elim h1ne.ne_empty
       fun hun ↦ hdisj.notMem_of_mem_right h2ne.some_mem (hun ▸ Set.mem_univ _),
   fun hno S hS0 hS1 ↦ by_contra fun hne ↦ hno ⟨S, Sᶜ,
     Set.nonempty_iff_ne_empty.mpr (not_or.mp hne).1, Set.nonempty_compl.mpr (not_or.mp hne).2,
     disjoint_compl_right, Set.union_compl_self S, fun i x hx y hy ↦ @lt_of_not_ge X (L i) _ _
       fun hyx ↦ hy ((by fin_cases i <;> assumption :
         S ∈ Set.linearOrderLowerSetFamily (L i)) hx hyx)⟩⟩
end TrivialChainIntersection

/-! ### 3. Lemma `JI` (Lemma 6.3) -/
section LemmaJI
variable {X : Type*} {c : ClosureOperator (Set X)} {L : Fin 2 → LinearOrder X}
private theorem Icc_inter_Icc_eq_singleton {a b₀ b₁ : c.Closeds}
    (ha₀ : a ≤ b₀) (ha₁ : a ≤ b₁) (hinf : a = b₀ ⊓ b₁) : Set.Icc a b₀ ∩ Set.Icc a b₁ = {a} :=
  Set.Subset.antisymm (fun z ⟨⟨hl, hr₀⟩, ⟨_, hr₁⟩⟩ ↦ le_antisymm
    ((inf_idem z ▸ inf_le_inf hr₀ hr₁).trans_eq hinf.symm) hl) (by simp [ha₀, ha₁])
variable (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
theorem eq_inf_cgChain (i : Fin 2) (A : c.Closeds) :
    A = cgChain c L hL i A ⊓ cgChain c L hL (otherIdx i) A := by
  apply Subtype.ext; have heq := congrArg Subtype.val (eq_iInf_cgChain c L hL A)
  rw [coe_iInf_closeds] at heq; rw [coe_inf_closeds, heq]; ext x
  simp only [Set.mem_iInter, Set.mem_inter_iff]
  fin_cases i <;> [exact Fin.forall_fin_two; exact Fin.forall_fin_two.trans and_comm]
theorem ptClosed_eq_inf_cgChainPt (i : Fin 2) (x : X) :
    ptClosed c x = cgChainPt c L hL i x ⊓ cgChainPt c L hL (otherIdx i) x :=
  cgChainPt_def c L hL i x ▸ cgChainPt_def c L hL (otherIdx i) x ▸ eq_inf_cgChain hL i _
theorem ptClosed_eq_inf_cgMeetIrred
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y}) [Finite X]
    (i : Fin 2) (x : X) :
    ptClosed c x = cgMeetIrred c L i x ⊓ cgMeetIrred c L (otherIdx i) x := by
  have hle (k) := (ptClosed_le_cgChainPt c L hL k x).trans (cgChainPt_le_cgMeetIrred c L hL k x)
  refine le_antisymm (le_inf (hle i) (hle (otherIdx i))) ?_
  obtain ⟨s, hs, hir⟩ := exists_infIrred_decomposition (ptClosed c x)
  refine hs ▸ Finset.le_inf fun m hm ↦ ?_
  obtain ⟨k, hk⟩ := Closeds.infIrred_mem_linearOrder hL (hir hm)
  have hM := cgMeetIrred_le_of_infIrred c L (hir hm) hk
    ((ptClosed_le_iff c x m).mp (hs ▸ Finset.inf_le (f := id) hm))
  fin_cases i <;> fin_cases k <;> first | exact inf_le_left.trans hM | exact inf_le_right.trans hM

/-- Lemma `JI` (1): `(x) = C_0(x) ⊓ C_1(x) = M_0(x) ⊓ M_1(x) = c_0 ⊓ c_1` for all
`c_i ∈ [(x), M_i(x)]`. -/
theorem ji1 [Finite X] (x : X) :
    ptClosed c x = cgChainPt c L hL 0 x ⊓ cgChainPt c L hL 1 x ∧
      ptClosed c x = cgMeetIrred c L 0 x ⊓ cgMeetIrred c L 1 x ∧
      ∀ c₀ ∈ Set.Icc (ptClosed c x) (cgMeetIrred c L 0 x),
        ∀ c₁ ∈ Set.Icc (ptClosed c x) (cgMeetIrred c L 1 x), c₀ ⊓ c₁ = ptClosed c x :=
  ⟨ptClosed_eq_inf_cgChainPt hL 0 x, ptClosed_eq_inf_cgMeetIrred hL 0 x, fun _ h0 _ h1 ↦
    le_antisymm ((inf_le_inf h0.2 h1.2).trans_eq (ptClosed_eq_inf_cgMeetIrred hL 0 x).symm)
      (le_inf h0.1 h1.1)⟩

/-- Lemma `JI` (2): `[(x), M_0(x)] ∩ [(x), M_1(x)] = {(x)}` and
`[(x), C_0(x)] ∩ [(x), C_1(x)] = {(x)}`. -/
theorem jiintersection [Finite X] (x : X) :
    Set.Icc (ptClosed c x) (cgMeetIrred c L 0 x) ∩
        Set.Icc (ptClosed c x) (cgMeetIrred c L 1 x) = {ptClosed c x} ∧
      Set.Icc (ptClosed c x) (cgChainPt c L hL 0 x) ∩
        Set.Icc (ptClosed c x) (cgChainPt c L hL 1 x) = {ptClosed c x} :=
  let h k := (ptClosed_le_cgChainPt c L hL k x).trans (cgChainPt_le_cgMeetIrred c L hL k x)
  ⟨Icc_inter_Icc_eq_singleton (h 0) (h 1) (ptClosed_eq_inf_cgMeetIrred hL 0 x),
   Icc_inter_Icc_eq_singleton (ptClosed_le_cgChainPt c L hL 0 x)
     (ptClosed_le_cgChainPt c L hL 1 x) (ptClosed_eq_inf_cgChainPt hL 0 x)⟩
private theorem mem_cgChain_of_covBy_of_not_le {i : Fin 2} {j x : X} {w : c.Closeds}
    (hc_i : cgChainPt c L hL i j ⋖ cgChainPt c L hL i x) (hnw : ¬ w ≤ cgChainPt c L hL i j) :
    x ∈ (cgChain c L hL i w : Set X) :=
  (((isChain_range_cgChain c L hL i).total (cgChainPt_mem_range c L hL i x) ⟨w, rfl⟩).elim id
    fun h ↦ h.eq_or_lt.elim (· ▸ le_rfl) fun hlt ↦ absurd hlt (hc_i.2
      (((isChain_range_cgChain c L hL i).total (cgChainPt_mem_range c L hL i j) ⟨w, rfl⟩).elim
        (fun h' ↦ lt_of_le_of_ne h' fun e ↦ hnw ((le_cgChain c L hL i w).trans_eq e.symm))
        fun h' ↦ absurd ((le_cgChain c L hL i w).trans h') hnw)))
    (mem_cgChainPt_self c L hL i x)
private theorem cgChainPt_covBy_le_of_mem_cgChain {i : Fin 2} {x x₁ : X} {d : c.Closeds}
    (hc_i : cgChainPt c L hL i x ⋖ cgChainPt c L hL i x₁) (hd : cgChainPt c L hL i x < d)
    (hx1 : x₁ ∈ (cgChain c L hL (otherIdx i) d : Set X)) : cgChainPt c L hL i x₁ ≤ d :=
  Set.Subset.trans (coe_cgChainPt_of_covBy c L hL hc_i).subset <| Set.insert_subset_iff.mpr
    ⟨eq_inf_cgChain hL i d ▸ ⟨mem_cgChain_of_covBy_of_not_le hL hc_i hd.not_ge, hx1⟩, hd.le⟩
private theorem cgChainPt_eq_cgMeetIrred_of_covBy_imp {i : Fin 2} {x x₁ : X}
    (hc_i : cgChainPt c L hL i x ⋖ cgChainPt c L hL i x₁)
    (hstep : ∀ d : c.Closeds, cgChainPt c L hL i x < d → cgChainPt c L hL i x₁ ≤ d) :
    cgChainPt c L hL i x = cgMeetIrred c L i x :=
  le_antisymm (cgChainPt_le_cgMeetIrred c L hL i x) (cgMeetIrred_le_of_infIrred c L
    ⟨not_isMax_iff.mpr ⟨_, hc_i.lt⟩, fun _ _ huv ↦ by_contra fun hne ↦ hc_i.lt.not_ge (huv ▸
      le_inf (hstep _ (lt_of_le_of_ne (huv ▸ inf_le_left) (Ne.symm (not_or.mp hne).1)))
        (hstep _ (lt_of_le_of_ne (huv ▸ inf_le_right) (Ne.symm (not_or.mp hne).2))))⟩
    (cgChain_mem_linearOrderLowerSetFamily c L hL i _) (mem_cgChainPt_self c L hL i x))

/-- Lemma `JI` (3), first repaired variant: if `C_i(x) ⋖ C_i(x₁)` and `x₁ ∈ C_{i'}(x)`, then
`C_i(x) = M_i(x)`. -/
theorem C_eq_M_of_mem {i : Fin 2} {x x₁ : X}
    (hc_i : cgChainPt c L hL i x ⋖ cgChainPt c L hL i x₁)
    (hx1 : x₁ ∈ (cgChainPt c L hL (otherIdx i) x : Set X)) :
    cgChainPt c L hL i x = cgMeetIrred c L i x :=
  cgChainPt_eq_cgMeetIrred_of_covBy_imp hL hc_i fun _ hd ↦ cgChainPt_covBy_le_of_mem_cgChain hL
    hc_i hd ((cgChain_mono c L hL _ ((ptClosed_le_iff c x _).mpr (hd.le
      (mem_cgChainPt_self c L hL i x)))) hx1)

/-- Lemma `JI` (3), second repaired variant: if `C_i(x) ⋖ C_i(x₁)`, `C_{i'}(x) ⋖ C_{i'}(x₁)`,
and `¬ C_i(x) ≤ C_{i'}(x)`, then `C_i(x) = M_i(x)`. -/
theorem C_eq_M_of_not_le {i : Fin 2} {x x₁ : X}
    (hc_i : cgChainPt c L hL i x ⋖ cgChainPt c L hL i x₁)
    (hc_i' : cgChainPt c L hL (otherIdx i) x ⋖ cgChainPt c L hL (otherIdx i) x₁)
    (hnle : ¬ cgChainPt c L hL i x ≤ cgChainPt c L hL (otherIdx i) x) :
    cgChainPt c L hL i x = cgMeetIrred c L i x :=
  cgChainPt_eq_cgMeetIrred_of_covBy_imp hL hc_i fun _ hd ↦ cgChainPt_covBy_le_of_mem_cgChain hL
    hc_i hd (cgChain_mono c L hL _ hd.le (mem_cgChain_of_covBy_of_not_le hL hc_i' hnle))

/-- Lemma `JI` (3), symmetric disjunction variant: if `C_0(x) ⋖ C_0(x₀)` and `C_1(x) ⋖ C_1(x₀)`,
then `C_0(x) = M_0(x) ∨ C_1(x) = M_1(x)`. -/
theorem C_eq_M_or {x x₀ : X}
    (hc0 : cgChainPt c L hL 0 x ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 x ⋖ cgChainPt c L hL 1 x₀) :
    cgChainPt c L hL 0 x = cgMeetIrred c L 0 x ∨ cgChainPt c L hL 1 x = cgMeetIrred c L 1 x :=
  (em (cgChainPt c L hL 0 x ≤ cgChainPt c L hL 1 x)).elim (fun h01 ↦
    (em (cgChainPt c L hL 1 x ≤ cgChainPt c L hL 0 x)).elim (fun h10 ↦ Or.inl
      (cgChainPt_eq_cgMeetIrred_of_covBy_imp hL hc0 fun _ hd ↦ cgChainPt_covBy_le_of_mem_cgChain
        hL hc0 hd (mem_cgChain_of_covBy_of_not_le hL hc1 (le_antisymm h01 h10 ▸ hd).not_ge)))
      (Or.inr ∘ C_eq_M_of_not_le hL hc1 hc0)) (Or.inl ∘ C_eq_M_of_not_le hL hc0 hc1)

/-- Lemma `JI` (4): for `a ≠ ⊥` and `i : Fin 2`, `C_i(a) = C_i(j)` for `j ∈ X` with `(j) ≤ a`. -/
theorem ji5 [Finite X] (hc : c.IsConvexGeometry) {a : c.Closeds} (ha : a ≠ ⊥) (i : Fin 2) :
    ∃ j : X, cgChain c L hL i a = cgChainPt c L hL i j ∧ ptClosed c j ≤ a :=
  let _ := L i
  let ⟨j, hj, hmax⟩ := (a : Set X).toFinite.exists_maximal
    (Set.nonempty_iff_ne_empty.mpr fun h ↦ ha (Subtype.ext (by simp [h, hc.closure_empty])))
  ⟨j, le_antisymm (fun _ hz ↦ let ⟨_, hy, hzy⟩ := (mem_cgChain_iff c L hL i a _).mp hz
      (mem_cgChainPt_iff c L hL i j _).mpr (hzy.trans ((le_total _ j).elim id (hmax hy))))
    (cgChain_mono c L hL i ((ptClosed_le_iff c j a).mpr hj)), (ptClosed_le_iff c j a).mpr hj⟩

/-- Lemma `JI` (5): if `C_i(p) ⋖ C_i(x)`, then `[⊥, C_i(x)] = [(x), C_i(x)] ∪ [⊥, C_i(p)]`
disjointly. -/
theorem ji10 {i : Fin 2} {x p : X} (hpx : cgChainPt c L hL i p ⋖ cgChainPt c L hL i x) :
    Set.Icc ⊥ (cgChainPt c L hL i x) =
        Set.Icc (ptClosed c x) (cgChainPt c L hL i x) ∪ Set.Icc ⊥ (cgChainPt c L hL i p) ∧
      Disjoint (Set.Icc (ptClosed c x) (cgChainPt c L hL i x))
        (Set.Icc ⊥ (cgChainPt c L hL i p)) :=
  ⟨Set.Subset.antisymm (fun u ⟨_, hux⟩ ↦ (em (ptClosed c x ≤ u)).elim (fun h ↦ Or.inl ⟨h, hux⟩)
      fun hxu ↦ Or.inr ⟨bot_le, fun _ hz ↦ ((coe_cgChainPt_of_covBy c L hL hpx).subset
        (hux hz)).resolve_left fun hEq ↦ hxu ((ptClosed_le_iff c x u).mpr (hEq ▸ hz))⟩)
    (Set.union_subset (fun _ ⟨_, h⟩ ↦ ⟨bot_le, h⟩) (fun _ ⟨_, h⟩ ↦ ⟨bot_le, h.trans hpx.le⟩)),
   Set.disjoint_left.mpr fun _ ⟨hxv, _⟩ ⟨_, hvp⟩ ↦
     not_mem_cgChainPt_of_covBy c L hL hpx ((ptClosed_le_iff c x _).mp (hxv.trans hvp))⟩

/-- Lemma `JI` (6): if `C_i(x) = ⊤`, then `(x) = C_{i'}(x)` (in the range of `cgChain i'`). -/
theorem jiCi_eq_top {i : Fin 2} {x : X} (htop : cgChainPt c L hL i x = ⊤) :
    ptClosed c x = cgChainPt c L hL (otherIdx i) x ∧
      ∃ S ∈ Set.range (cgChain c L hL (otherIdx i)), ptClosed c x = S :=
  have heq := (ptClosed_eq_inf_cgChainPt hL i x).trans (htop ▸ top_inf_eq _)
  ⟨heq, _, cgChainPt_mem_range c L hL (otherIdx i) x, heq⟩
end LemmaJI

/-! ### 4. Lemma `theyarecomps` (Lemma 6.4) -/
section TheyAreComps
variable {X : Type*} {c : ClosureOperator (Set X)} {L : Fin 2 → LinearOrder X}
variable (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
private def ltChainPt (i : Fin 2) (j : X) : c.Closeds :=
  ⟨{y | @LT.lt X (L i).toLT y j}, c.mem_closedSetFamily_iff.mp
    (Set.mem_closedSetFamily_of_mem_linearOrderLowerSetFamily hL fun _ _ ha hba ↦
      @lt_of_le_of_lt X (L i).toPreorder _ _ j hba ha)⟩
private theorem lt_of_not_mem_cgChainPt {i : Fin 2} {j x : X}
    (hx : x ∉ (cgChainPt c L hL i j : Set X)) : @LT.lt X (L i).toLT j x :=
  @lt_of_not_ge X (L i) _ _ ((mem_cgChainPt_iff c L hL i j x).not.mp hx)
private theorem lt_of_covBy_of_not_mem {i : Fin 2} {j x y : X}
    (hc_i : cgChainPt c L hL i j ⋖ cgChainPt c L hL i y)
    (hx : x ∉ (cgChainPt c L hL i j : Set X)) (hne : y ≠ x) : @LT.lt X (L i).toLT y x :=
  @lt_of_le_of_ne X (L i).toPartialOrder y x (@le_of_not_gt X (L i) y x fun hlt ↦
    ((cgChainPt_covBy_iff c L hL i j y).mp hc_i).2 (lt_of_not_mem_cgChainPt hL hx) hlt) hne

/-- For every `i : Fin 2` and `j : X`, the complement of `[(j), C_i(j)]` is join-closed. -/
theorem supClosed_compl_Icc_ptClosed_cgChainPt (i : Fin 2) (j : X) :
    SupClosed (Set.Icc (ptClosed c j) (cgChainPt c L hL i j))ᶜ := fun _ hu _ hv ⟨hju, huv⟩ ↦
  have hlt {w} (hw : w ∉ Set.Icc (ptClosed c j) (cgChainPt c L hL i j))
      (hwj : w ≤ cgChainPt c L hL i j) : w ≤ ltChainPt hL i j := fun y hy ↦
    @lt_of_le_of_ne X (L i).toPartialOrder y j ((mem_cgChainPt_iff c L hL i j y).mp (hwj hy))
      fun heq ↦ hw ⟨(ptClosed_le_iff c j w).mpr (heq ▸ hy), hwj⟩
  @lt_irrefl X (L i).toPreorder j ((sup_le (hlt hu (le_sup_left.trans huv))
    (hlt hv (le_sup_right.trans huv))) ((ptClosed_le_iff c j _).mp hju))
private theorem inf_ptClosed_covBy [Finite X] (hc : c.IsConvexGeometry) {i : Fin 2} {j x : X}
    (hc_i : cgChainPt c L hL i j ⋖ cgChainPt c L hL i x) :
    cgChainPt c L hL i j ⊓ ptClosed c x ⋖ ptClosed c x :=
  have htop := inf_of_le_right (ptClosed_le_cgChainPt c L hL i x)
  (Lattice.isLowerModularLattice_iff_inf_covBy_or_eq.mp hc.isLowerModularLattice_closeds _ _
    (ptClosed c x) hc_i).elim (fun heq ↦ absurd ((ptClosed_le_iff c x _).mp
      ((htop ▸ heq).symm ▸ inf_le_left)) (not_mem_cgChainPt_of_covBy c L hL hc_i))
    fun hcov ↦ by rwa [htop] at hcov
private theorem ptClosed_lt_of_covBy_of_not_mem {i : Fin 2} {j x : X}
    (hc_i : cgChainPt c L hL i j ⋖ cgChainPt c L hL i x)
    (hx_not : x ∉ (cgChainPt c L hL (otherIdx i) j : Set X)) : ptClosed c j < ptClosed c x :=
  lt_of_le_of_ne ((ptClosed_le_iff c j _).mpr (ptClosed_eq_inf_cgChainPt hL i x ▸
    ⟨(mem_cgChainPt_iff c L hL i x j).mpr ((cgChainPt_le_cgChainPt_iff c L hL i j x).mp hc_i.le),
     (mem_cgChainPt_iff c L hL (otherIdx i) x j).mpr
       (@le_of_lt X (L (otherIdx i)).toPreorder _ _ (lt_of_not_mem_cgChainPt hL hx_not))⟩))
    fun heq ↦ not_mem_cgChainPt_of_covBy c L hL hc_i
      ((ptClosed_le_iff c x _).mp (heq.symm ▸ ptClosed_le_cgChainPt c L hL i j))
private theorem uniqueCover_ptClosed_eq_of_covBy [Finite X] (hc : c.IsConvexGeometry)
    {j x : X} (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x) :
    (supIrred_ptClosed hc x).uniqueCover = ptClosed c j ∧ ptClosed c j ⋖ ptClosed c x ∧
      ∀ i : Fin 2, cgChainPt c L hL i j ⊓ ptClosed c x = ptClosed c j :=
  have hcov (i : Fin 2) : cgChainPt c L hL i j ⊓ ptClosed c x =
      (supIrred_ptClosed hc x).uniqueCover := (supIrred_ptClosed hc x).eq_uniqueCover_of_covBy
    (inf_ptClosed_covBy hL hc (by fin_cases i <;> assumption))
  have hj_le : ptClosed c j ≤ (supIrred_ptClosed hc x).uniqueCover := (hcov 0).symm ▸ le_inf
    (ptClosed_le_cgChainPt c L hL 0 j) (ptClosed_eq_inf_cgChainPt hL 0 x ▸ le_inf
      ((ptClosed_le_cgChainPt c L hL 0 j).trans hc0.le)
      ((ptClosed_le_cgChainPt c L hL 1 j).trans hc1.le))
  have hu := Set.mem_singleton_iff.mp ((jiintersection hL j).2 ▸
    ⟨⟨hj_le, hcov 0 ▸ inf_le_left⟩, ⟨hj_le, hcov 1 ▸ inf_le_left⟩⟩)
  ⟨hu, hu ▸ (supIrred_ptClosed hc x).uniqueCover_covBy, fun i ↦ (hcov i).trans hu⟩
private theorem isMaximalSublattice_of_ptClosed_witness (C : Set c.Closeds) (j : X)
    (hjC : ptClosed c j ∈ C) (hC : C ⊆ Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
      Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j))
    (S : Sublattice c.Closeds) (hS : (S : Set c.Closeds) = Cᶜ)
    (hwit : ∀ w ∈ C, ∀ T : Sublattice c.Closeds, S ≤ T → w ∈ T → ptClosed c j ∈ T) :
    IsMaximalSublattice S := by
  classical
  have memS {z} (hz : z ∉ C) : z ∈ S := show z ∈ (S : Set c.Closeds) from hS ▸ hz
  refine (isMaximalSublattice_iff_isCoatom S).mpr ⟨fun ht ↦ (hS ▸ (ht ▸ Set.mem_univ _ :
    ptClosed c j ∈ (S : Set c.Closeds))) hjC, fun T hST ↦ Sublattice.coe_eq_univ.mp <|
      Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  obtain ⟨w, hwT, hwS⟩ := Set.not_subset.mp hST.not_ge
  have hjT := hwit w (by_contra fun hn ↦ hwS (memS hn)) T hST.le hwT
  have step (i) (hz : z ∈ Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) : z ∈ T :=
    (le_antisymm (fun u hu ↦ coe_sup_closeds c _ _ ▸ c.le_closure _ ((eq_or_ne u j).elim
      (fun h ↦ Or.inl (h ▸ (ptClosed_le_iff c j _).mp le_rfl)) fun h ↦ Or.inr ⟨hu,
        @lt_of_le_of_ne X (L i).toPartialOrder u j
          ((mem_cgChainPt_iff c L hL i j u).mp (hz.2 hu)) h⟩)) (sup_le hz.1 inf_le_left) :
      z = ptClosed c j ⊔ (z ⊓ ltChainPt hL i j)) ▸
    T.sup_mem hjT (hST.le (memS fun hm ↦ @lt_irrefl X (L i).toPreorder j
      ((ptClosed_le_iff c j _).mp ((hC hm).elim And.left And.left)).2))
  exact if hzC : z ∈ C then (hC hzC).elim (step 0) (step 1) else hST.le (memS hzC)
theorem theyarecomps_1a_isSublattice {j x₀ : X}
    (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x₀) :
    IsSublattice (Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
      Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j))ᶜ :=
  ⟨(Set.compl_union _ _).symm ▸ (supClosed_compl_Icc_ptClosed_cgChainPt hL 0 j).inter
      (supClosed_compl_Icc_ptClosed_cgChainPt hL 1 j), fun _ hu _ hv huv ↦
    let hle := huv.elim And.left And.left
    let hx {w} (hw : w ∉ Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
        Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j)) (hjw : ptClosed c j ≤ w) :
        x₀ ∈ (w : Set X) := eq_inf_cgChain hL 0 w ▸
      ⟨mem_cgChain_of_covBy_of_not_le hL hc0 (hw <| Or.inl ⟨hjw, ·⟩),
       mem_cgChain_of_covBy_of_not_le hL hc1 (hw <| Or.inr ⟨hjw, ·⟩)⟩
    let h_in := ⟨hx hu (hle.trans inf_le_left), hx hv (hle.trans inf_le_right)⟩
    huv.elim (fun h ↦ not_mem_cgChainPt_of_covBy c L hL hc0 (h.2 h_in))
      fun h ↦ not_mem_cgChainPt_of_covBy c L hL hc1 (h.2 h_in)⟩
private theorem isMaximalSublattice_compl_union_Icc [Finite X] (hc : c.IsConvexGeometry)
    {j x₀ : X} (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x₀) :
    IsMaximalSublattice (Sublattice.ofIsSublattice _
      (theyarecomps_1a_isSublattice hL hc0 hc1)) :=
  have ⟨_, hjx, hinf⟩ := uniqueCover_ptClosed_eq_of_covBy hL hc hc0 hc1
  isMaximalSublattice_of_ptClosed_witness hL _ j
    (Or.inl ⟨le_rfl, ptClosed_le_cgChainPt c L hL 0 j⟩) Set.Subset.rfl _ rfl fun _ hw T hST hwT ↦
    have hxT : ptClosed c x₀ ∈ T := hST fun h ↦ h.elim
      (fun h0 ↦ not_mem_cgChainPt_of_covBy c L hL hc0 ((ptClosed_le_iff c x₀ _).mp h0.2))
      fun h1 ↦ not_mem_cgChainPt_of_covBy c L hL hc1 ((ptClosed_le_iff c x₀ _).mp h1.2)
    (hw.elim (fun h ↦ le_antisymm ((inf_le_inf_right _ h.2).trans_eq (hinf 0))
        (le_inf h.1 hjx.le))
      (fun h ↦ le_antisymm ((inf_le_inf_right _ h.2).trans_eq (hinf 1))
        (le_inf h.1 hjx.le))) ▸ T.inf_mem hwT hxT
private theorem ptClosed_eq_cgChainPt_iff [Finite X] (hc : c.IsConvexGeometry) {j x₀ : X}
    {i : Fin 2} (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x₀) :
    ptClosed c j = cgChainPt c L hL i j ↔ ptClosed c x₀ = cgChainPt c L hL i x₀ :=
  let hjx := (uniqueCover_ptClosed_eq_of_covBy hL hc hc0 hc1).2.1
  let hci : cgChainPt c L hL i j ⋖ cgChainPt c L hL i x₀ := by fin_cases i <;> assumption
  ⟨fun h ↦ ((h ▸ hci).eq_or_eq hjx.le (ptClosed_le_cgChainPt c L hL i x₀)).resolve_left
     hjx.ne.symm, fun h ↦ ((hjx.eq_or_eq (ptClosed_le_cgChainPt c L hL i j)
       (h ▸ hci).lt.le).resolve_right (h ▸ hci).lt.ne).symm⟩

/-- Lemma `theyarecomps` (1a): when `x₀ = x₁` and `(x₀)` is on neither chain, `(j)` is on
neither chain and `([(j), C_0(j)] ∪ [(j), C_1(j)])ᶜ` is a maximal sublattice. -/
theorem theyarecomps_1a [Finite X] (hc : c.IsConvexGeometry) {j x₀ : X}
    (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x₀)
    (hne0 : ptClosed c x₀ ≠ cgChainPt c L hL 0 x₀)
    (hne1 : ptClosed c x₀ ≠ cgChainPt c L hL 1 x₀) :
    ptClosed c j ≠ cgChainPt c L hL 0 j ∧ ptClosed c j ≠ cgChainPt c L hL 1 j ∧
      IsMaximalSublattice (Sublattice.ofIsSublattice
        (Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
          Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j))ᶜ
        (theyarecomps_1a_isSublattice hL hc0 hc1)) :=
  ⟨mt (ptClosed_eq_cgChainPt_iff hL hc (i := 0) hc0 hc1).mp hne0,
   mt (ptClosed_eq_cgChainPt_iff hL hc (i := 1) hc0 hc1).mp hne1,
   isMaximalSublattice_compl_union_Icc hL hc hc0 hc1⟩
private theorem Icc_union_eq_Icc_of_eq {j : X} {i : Fin 2}
    (hji : ptClosed c j = cgChainPt c L hL i j) :
    Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
        Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j) =
      Set.Icc (ptClosed c j) (cgChainPt c L hL (otherIdx i) j) := by
  fin_cases i <;>
    [apply Set.union_eq_self_of_subset_left; apply Set.union_eq_self_of_subset_right]
  all_goals exact fun _ ⟨h1, h2⟩ ↦
    ⟨h1, le_antisymm (h2.trans hji.symm.le) h1 ▸ ptClosed_le_cgChainPt c L hL _ j⟩
theorem theyarecomps_1b_isSublattice [Finite X] (hc : c.IsConvexGeometry)
    {j x₀ : X} {i : Fin 2} (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x₀)
    (hxi : ptClosed c x₀ = cgChainPt c L hL i x₀) :
    IsSublattice (Set.Icc (ptClosed c j) (cgChainPt c L hL (otherIdx i) j))ᶜ :=
  Icc_union_eq_Icc_of_eq hL ((ptClosed_eq_cgChainPt_iff hL hc hc0 hc1).mpr hxi) ▸
    theyarecomps_1a_isSublattice hL hc0 hc1

/-- Lemma `theyarecomps` (1b): when `x₀ = x₁` and `(x₀) ∈ C_i`, `(j) = C_i(j) ≠ C_{i'}(j)` and
`[(j), C_{i'}(j)]ᶜ` is a maximal sublattice. -/
theorem theyarecomps_1b [Finite X] (hc : c.IsConvexGeometry)
    (htriv : HasTrivialChainIntersection L) {j x₀ : X} {i : Fin 2}
    (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x₀)
    (hxi : ptClosed c x₀ = cgChainPt c L hL i x₀) :
    ptClosed c j = cgChainPt c L hL i j ∧ ptClosed c j ≠ cgChainPt c L hL (otherIdx i) j ∧
      IsMaximalSublattice (Sublattice.ofIsSublattice
        (Set.Icc (ptClosed c j) (cgChainPt c L hL (otherIdx i) j))ᶜ
        (theyarecomps_1b_isSublattice hL hc hc0 hc1 hxi)) :=
  have hji := (ptClosed_eq_cgChainPt_iff hL hc hc0 hc1).mpr hxi
  ⟨hji, fun heq ↦ (htriv.eq_empty_or_univ i
      (cgChainPt_def c L hL i j ▸ cgChain_mem_linearOrderLowerSetFamily c L hL i _)
      (hji.symm.trans heq ▸ cgChainPt_def c L hL (otherIdx i) j ▸
        cgChain_mem_linearOrderLowerSetFamily c L hL (otherIdx i) _)).elim
      (fun hemp ↦ (hemp ▸ mem_cgChainPt_self c L hL i j : j ∈ (∅ : Set X))) fun huniv ↦
      not_mem_cgChainPt_of_covBy c L hL (by fin_cases i <;> assumption :
        cgChainPt c L hL i j ⋖ cgChainPt c L hL i x₀) (huniv ▸ Set.mem_univ x₀),
    (Sublattice.ext fun _ ↦ by simp [Icc_union_eq_Icc_of_eq hL hji] :
      Sublattice.ofIsSublattice _ (theyarecomps_1b_isSublattice hL hc hc0 hc1 hxi) =
        Sublattice.ofIsSublattice _ (theyarecomps_1a_isSublattice hL hc0 hc1)) ▸
      isMaximalSublattice_compl_union_Icc hL hc hc0 hc1⟩
theorem theyarecomps_2_isSublattice {j : X} {x_seq : Fin 2 → X} {i : Fin 2}
    (hcov : cgChainPt c L hL i j ⋖ cgChainPt c L hL i (x_seq i))
    (hmem : x_seq i ∈ (cgChainPt c L hL (otherIdx i) j : Set X)) :
    IsSublattice (Set.Icc (ptClosed c j) (cgChainPt c L hL i j))ᶜ :=
  ⟨supClosed_compl_Icc_ptClosed_cgChainPt hL i j, fun _ hu _ hv ⟨hju, huv⟩ ↦
    let hx {w} (h : ptClosed c j ≤ w) (hw : w ∉ Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) :
        x_seq i ∈ (w : Set X) := eq_inf_cgChain hL i w ▸
      ⟨mem_cgChain_of_covBy_of_not_le hL hcov fun h' ↦ hw ⟨h, h'⟩, cgChain_mono c L hL _ h hmem⟩
    not_mem_cgChainPt_of_covBy c L hL hcov
      (huv ⟨hx (hju.trans inf_le_left) hu, hx (hju.trans inf_le_right) hv⟩)⟩

/-- Lemma `theyarecomps` (2): if `x₀ ≠ x₁` and `x_i ∈ C_{i'}(j)`, then `[(j), C_i(j)]ᶜ` is a
maximal sublattice. -/
theorem theyarecomps_2 {j : X} {x_seq : Fin 2 → X} {i : Fin 2}
    (hcov : cgChainPt c L hL i j ⋖ cgChainPt c L hL i (x_seq i))
    (hmem : x_seq i ∈ (cgChainPt c L hL (otherIdx i) j : Set X)) :
    IsMaximalSublattice (Sublattice.ofIsSublattice
      (Set.Icc (ptClosed c j) (cgChainPt c L hL i j))ᶜ
      (theyarecomps_2_isSublattice hL hcov hmem)) :=
  isMaximalSublattice_of_ptClosed_witness hL (Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) j
    ⟨le_rfl, ptClosed_le_cgChainPt c L hL i j⟩ (by fin_cases i <;>
      [exact Set.subset_union_left; exact Set.subset_union_right]) _ rfl
    fun _ hw T hST hwT ↦ (le_antisymm ((inf_le_inf_right _ hw.2).trans_eq
      (ptClosed_eq_inf_cgChainPt hL i j).symm)
      (le_inf hw.1 (ptClosed_le_cgChainPt c L hL (otherIdx i) j))) ▸
      T.inf_mem hwT (hST fun ⟨_, hle⟩ ↦ not_mem_cgChainPt_of_covBy c L hL hcov (hle hmem))

/-- Lemma `theyarecomps` (3a), repaired: when `x₀ ≠ x₁`, `x_i ∉ C_{i'}(j)`, and
`¬ C_{i'}(x_{i'}) ≤ C_i(j)`, `[(j), C_i(j)]ᶜ` is not a sublattice. -/
theorem theyarecomps_3_not_isSublattice [Finite X] (hc : c.IsConvexGeometry)
    {j : X} {x_seq : Fin 2 → X} {i : Fin 2} (hne : x_seq 0 ≠ x_seq 1)
    (hc_i : cgChainPt c L hL i j ⋖ cgChainPt c L hL i (x_seq i))
    (hc_i' : cgChainPt c L hL (otherIdx i) j ⋖ cgChainPt c L hL (otherIdx i) (x_seq (otherIdx i)))
    (hnot_mem : x_seq i ∉ (cgChainPt c L hL (otherIdx i) j : Set X))
    (hnot_le : ¬ cgChainPt c L hL (otherIdx i) (x_seq (otherIdx i)) ≤ cgChainPt c L hL i j) :
    ¬ IsSublattice (Set.Icc (ptClosed c j) (cgChainPt c L hL i j))ᶜ := fun his ↦
  let i' := otherIdx i; let u := ptClosed c (x_seq i); let v := cgChainPt c L hL i' (x_seq i')
  have huv_lt : u ⊓ v < u := lt_of_le_of_ne inf_le_left fun heq ↦
    @not_le_of_gt X (L i').toPreorder _ _
      (lt_of_covBy_of_not_mem hL hc_i' hnot_mem (by fin_cases i <;> [exact hne.symm; exact hne]))
      ((mem_cgChainPt_iff c L hL i' _ _).mp
        (((ptClosed_le_iff c (x_seq i) (u ⊓ v)).mp (heq.symm ▸ le_rfl)).2))
  his.infClosed (fun h ↦ not_mem_cgChainPt_of_covBy c L hL hc_i ((ptClosed_le_iff c _ _).mp h.2))
    (fun h ↦ hnot_le h.2) ⟨le_inf (ptClosed_lt_of_covBy_of_not_mem hL hc_i hnot_mem).le
      ((ptClosed_le_cgChainPt c L hL i' j).trans hc_i'.le),
    ((supIrred_ptClosed hc (x_seq i)).lt_iff_le_uniqueCover.mp huv_lt).trans
      (((supIrred_ptClosed hc (x_seq i)).eq_uniqueCover_of_covBy
        (inf_ptClosed_covBy hL hc hc_i)).symm ▸ inf_le_left)⟩

/-- Lemma `theyarecomps` (3b), repaired: whenever `x₀ ≠ x₁` and `x_i ∉ C_{i'}(j)`,
`[(j), C_i(j)]ᶜ` is never a maximal sublattice. -/
theorem theyarecomps_3_not_isMaximalSublattice [Finite X] (hc : c.IsConvexGeometry)
    {j : X} {x_seq : Fin 2 → X} {i : Fin 2} (hne : x_seq 0 ≠ x_seq 1)
    (hc_i : cgChainPt c L hL i j ⋖ cgChainPt c L hL i (x_seq i))
    (hc_i' : cgChainPt c L hL (otherIdx i) j ⋖ cgChainPt c L hL (otherIdx i) (x_seq (otherIdx i)))
    (hnot_mem : x_seq i ∉ (cgChainPt c L hL (otherIdx i) j : Set X)) (S : Sublattice c.Closeds)
    (hS : (S : Set c.Closeds) = (Set.Icc (ptClosed c j) (cgChainPt c L hL i j))ᶜ) :
    ¬ IsMaximalSublattice S := by
  intro hmax; let i' := otherIdx i; let C := cgChainPt c L hL; let P := ptClosed c
  by_cases hle : C i' (x_seq i') ≤ C i j
  · have hm' : x_seq i' ∈ (C (otherIdx i') j : Set X) :=
      otherIdx_otherIdx i ▸ hle (mem_cgChainPt_self c L hL i' (x_seq i'))
    let T := Sublattice.ofIsSublattice _ (theyarecomps_2_isSublattice hL hc_i' hm')
    have hlt : C i' j < C i j := hc_i'.lt.trans_le hle
    have hS' {z} : z ∈ (S : Set c.Closeds) ↔ z ∉ Set.Icc (P j) (C i j) := hS ▸ Iff.rfl
    exact absurd (hmax.eq_top_of_lt <| lt_of_le_of_ne
      (fun _ hz ⟨h1, h2⟩ ↦ hS'.mp hz ⟨h1, h2.trans hlt.le⟩) fun e ↦ hS'.mp (e ▸
        show C i j ∈ T from fun ⟨_, h⟩ ↦ hlt.not_ge h) ⟨ptClosed_le_cgChainPt c L hL i j, le_rfl⟩)
      fun e ↦ (e ▸ Set.mem_univ _ : P j ∈ (T : Set c.Closeds))
        ⟨le_rfl, ptClosed_le_cgChainPt c L hL i' j⟩
  · exact theyarecomps_3_not_isSublattice hL hc hne hc_i hc_i' hnot_mem hle (hS ▸ S.isSublattice)

/-- Note after Lemma `theyarecomps` (case `1a`): when `x₀ = x₁` and `(x₀)` lies on neither
chain, `C_0(j) = M_0(j)` and `C_1(j) = M_1(j)`. -/
theorem theyarecomps_1a_cgMeetIrred [Finite X] (hc : c.IsConvexGeometry) {j x₀ : X}
    (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x₀)
    (hne0 : ptClosed c x₀ ≠ cgChainPt c L hL 0 x₀)
    (hne1 : ptClosed c x₀ ≠ cgChainPt c L hL 1 x₀) :
    cgChainPt c L hL 0 j = cgMeetIrred c L 0 j ∧ cgChainPt c L hL 1 j = cgMeetIrred c L 1 j := by
  obtain ⟨h0, h1, _⟩ := theyarecomps_1a hL hc hc0 hc1 hne0 hne1
  refine ⟨C_eq_M_of_not_le hL hc0 hc1 fun hle ↦ h0 ?_,
    C_eq_M_of_not_le hL hc1 (otherIdx_one.symm ▸ hc0) fun hle ↦ h1 ?_⟩
  · exact (ptClosed_eq_inf_cgChainPt hL 0 j).trans (inf_eq_left.mpr hle)
  · exact (ptClosed_eq_inf_cgChainPt hL 1 j).trans (inf_eq_left.mpr hle)

/-- Note after Lemma `theyarecomps` (case `1b`, repaired subscript): when `x₀ = x₁` and
`(x₀) ∈ C_i`, the maximal element `C_{i'}(j)` of the complement interval satisfies
`C_{i'}(j) = M_{i'}(j)` (repaired from literal `C_i(j) = M_i(j)`). -/
theorem theyarecomps_1b_cgMeetIrred [Finite X] (hc : c.IsConvexGeometry)
    {j x₀ : X} {i : Fin 2}
    (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x₀)
    (hxi : ptClosed c x₀ = cgChainPt c L hL i x₀) :
    cgChainPt c L hL (otherIdx i) j = cgMeetIrred c L (otherIdx i) j := by
  have hc_i : cgChainPt c L hL i j ⋖ cgChainPt c L hL i x₀ := by fin_cases i <;> assumption
  have hc_i' : cgChainPt c L hL (otherIdx i) j ⋖ cgChainPt c L hL (otherIdx i) x₀ := by
    fin_cases i <;> assumption
  by_cases hle : cgChainPt c L hL (otherIdx i) j ≤ cgChainPt c L hL i j
  · have hji := (ptClosed_eq_cgChainPt_iff hL hc hc0 hc1).mpr hxi
    have heq : cgChainPt c L hL (otherIdx i) j = cgChainPt c L hL i j :=
      le_antisymm hle (hji ▸ ptClosed_le_cgChainPt c L hL (otherIdx i) j)
    exact cgChainPt_eq_cgMeetIrred_of_covBy_imp hL hc_i' fun _ hd ↦
      cgChainPt_covBy_le_of_mem_cgChain hL hc_i' hd
        ((otherIdx_otherIdx i).symm ▸ mem_cgChain_of_covBy_of_not_le hL hc_i (heq ▸ hd).not_ge)
  · exact C_eq_M_of_not_le hL hc_i' ((otherIdx_otherIdx i).symm ▸ hc_i)
      ((otherIdx_otherIdx i).symm ▸ hle)

/-- Note after Lemma `theyarecomps` (case `2`): when `x_i ∈ C_{i'}(j)` and `C_i(j) ⋖ C_i(x_i)`,
`C_i(j) = M_i(j)`. -/
theorem theyarecomps_2_cgMeetIrred {j : X} {x_seq : Fin 2 → X} {i : Fin 2}
    (hcov : cgChainPt c L hL i j ⋖ cgChainPt c L hL i (x_seq i))
    (hmem : x_seq i ∈ (cgChainPt c L hL (otherIdx i) j : Set X)) :
    cgChainPt c L hL i j = cgMeetIrred c L i j :=
  C_eq_M_of_mem hL hcov hmem
end TheyAreComps

/-! ### 5. Lemma `allfoursect6lemmas` (Lemma 6.5) -/
section AllFourSect6Lemmas
variable {X : Type*} {c : ClosureOperator (Set X)} {L : Fin 2 → LinearOrder X}
variable (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
private theorem ptClosed_mem_of_lt [Finite X] (hc : c.IsConvexGeometry) (S : Sublattice c.Closeds)
    {j x : X} (hjmax : Maximal (fun u : c.Closeds ↦ SupIrred u ∧ u ∈ complSet S) (ptClosed c j))
    (hjx : ptClosed c j < ptClosed c x) : ptClosed c x ∈ S := by_contra fun hxnot ↦
  hjx.not_ge (hjmax.le_of_ge ⟨supIrred_ptClosed hc x, (mem_complSet_iff S _).mpr hxnot⟩ hjx.le)
private theorem inf_ptClosed_le_uniqueCover [Finite X] (hc : c.IsConvexGeometry)
    {x : X} {b : c.Closeds} (hnb : ¬ ptClosed c x ≤ b) :
    b ⊓ ptClosed c x ≤ (supIrred_ptClosed hc x).uniqueCover :=
  (supIrred_ptClosed hc x).lt_iff_le_uniqueCover.mp
    (lt_of_le_of_ne inf_le_right fun heq ↦ hnb (heq ▸ inf_le_left))
private theorem not_mem_compl_of_inf_eq {S : Sublattice c.Closeds} {j a b : c.Closeds}
    (hj : j ∈ complSet S) (ha : a ∈ S) (hba : b ⊓ a = j) : b ∈ complSet S :=
  (mem_complSet_iff S b).mpr fun hb ↦ (mem_complSet_iff S j).mp hj (hba ▸ S.inf_mem hb ha)

/-- Lemma 6.5 (1): if `(j)` is maximal join-irreducible in `complSet S` and `C_i(j) ⋖ C_i(x)`
for both `i = 0, 1`, then `[(j), C_0(j)] ∪ [(j), C_1(j)] ⊆ complSet S`. -/
theorem maxji1 [Finite X] (hc : c.IsConvexGeometry) (S : Sublattice c.Closeds) {j : X}
    (hjmax : Maximal (fun u : c.Closeds ↦ SupIrred u ∧ u ∈ complSet S) (ptClosed c j))
    (hex : ∃ x : X, ∀ i : Fin 2, cgChainPt c L hL i j ⋖ cgChainPt c L hL i x) :
    Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
      Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j) ⊆ complSet S :=
  let ⟨x, hx⟩ := hex
  let ⟨huc, hjx, _⟩ := uniqueCover_ptClosed_eq_of_covBy hL hc (hx 0) (hx 1)
  fun _ hb ↦ not_mem_compl_of_inf_eq hjmax.prop.2 (ptClosed_mem_of_lt hc S hjmax hjx.lt)
    (le_antisymm (huc ▸ inf_ptClosed_le_uniqueCover hc fun hxb ↦ hb.elim
      (fun h ↦ not_mem_cgChainPt_of_covBy c L hL (hx 0)
        ((ptClosed_le_iff c x _).mp (hxb.trans h.2)))
      (fun h ↦ not_mem_cgChainPt_of_covBy c L hL (hx 1)
        ((ptClosed_le_iff c x _).mp (hxb.trans h.2))))
      (le_inf (hb.elim And.left And.left) hjx.le))
private theorem uniqueCover_ptClosed_mem_Icc_of_not_mem [Finite X] (hc : c.IsConvexGeometry)
    (S : Sublattice c.Closeds) {j x : X} {i : Fin 2}
    (hjmax : Maximal (fun u : c.Closeds ↦ SupIrred u ∧ u ∈ complSet S) (ptClosed c j))
    (hc_i : cgChainPt c L hL i j ⋖ cgChainPt c L hL i x)
    (hx_not : x ∉ (cgChainPt c L hL (otherIdx i) j : Set X)) :
    ptClosed c x ∈ S ∧
      (supIrred_ptClosed hc x).uniqueCover ∈ Set.Icc (ptClosed c j) (cgChainPt c L hL i j) :=
  have hjx := ptClosed_lt_of_covBy_of_not_mem hL hc_i hx_not
  ⟨ptClosed_mem_of_lt hc S hjmax hjx,
   ((supIrred_ptClosed hc x).eq_uniqueCover_of_covBy (inf_ptClosed_covBy hL hc hc_i)).symm ▸
     ⟨le_inf (ptClosed_le_cgChainPt c L hL i j) hjx.le, inf_le_left⟩⟩

/-- Lemma 6.5 (2): if `(j)` is maximal join-irreducible in `complSet S` and `C_0(j) ⋖ C_0(x₀)`,
`C_1(j) ⋖ C_1(x₁)` with `x₀ ≠ x₁`, then `x₀ ∈ C_1(j) ∨ x₁ ∈ C_0(j)`. -/
theorem maxji_comparable [Finite X] (hc : c.IsConvexGeometry) (S : Sublattice c.Closeds)
    {j x₀ x₁ : X}
    (hjmax : Maximal (fun u : c.Closeds ↦ SupIrred u ∧ u ∈ complSet S) (ptClosed c j))
    (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x₀)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x₁) (hne : x₀ ≠ x₁) :
    x₀ ∈ (cgChainPt c L hL 1 j : Set X) ∨ x₁ ∈ (cgChainPt c L hL 0 j : Set X) := by
  by_contra! hnot; let P := ptClosed c; let C := cgChainPt c L hL
  obtain ⟨hx0S, huc0⟩ := uniqueCover_ptClosed_mem_Icc_of_not_mem hL hc S hjmax hc0 hnot.1
  obtain ⟨hx1S, huc1⟩ := uniqueCover_ptClosed_mem_Icc_of_not_mem hL hc S hjmax hc1 hnot.2
  have hnl {k a b} (hc' : C k j ⋖ C k a) (hb : b ∉ (C k j : Set X)) (hab : a ≠ b) : ¬ P b ≤ P a :=
    fun hle ↦ @not_le_of_gt X (L k).toPreorder _ _ (lt_of_covBy_of_not_mem hL hc' hb hab)
      ((mem_cgChainPt_iff c L hL k _ _).mp ((ptClosed_le_cgChainPt c L hL k _)
        ((ptClosed_le_iff c _ _).mp hle)))
  exact (mem_complSet_iff S _).mp hjmax.prop.2 (le_antisymm ((le_inf ((inf_comm (P x₀) _ ▸
      inf_ptClosed_le_uniqueCover hc (hnl hc1 hnot.1 hne.symm)).trans huc0.2)
    ((inf_ptClosed_le_uniqueCover hc (hnl hc0 hnot.2 hne)).trans huc1.2)).trans_eq
      (ptClosed_eq_inf_cgChainPt hL 0 j).symm)
    (le_inf (huc0.1.trans (supIrred_ptClosed hc x₀).uniqueCover_covBy.le)
      (huc1.1.trans (supIrred_ptClosed hc x₁).uniqueCover_covBy.le)) ▸ S.inf_mem hx0S hx1S)

/-- Lemma 6.5 (3): if `C_{i'}(j) ⋖ C_{i'}(x_{i'})` with `(j)` maximal join-irreducible in
`complSet S`, then either `[(j), C_i(j)] ⊆ complSet S`, or `x_{i'} ∈ C_i(j)` and
`[(j), C_{i'}(j)] ⊆ complSet S`. -/
theorem maxji2 [Finite X] (hc : c.IsConvexGeometry) (S : Sublattice c.Closeds)
    {j : X} {x_seq : Fin 2 → X} {i : Fin 2}
    (hjmax : Maximal (fun u : c.Closeds ↦ SupIrred u ∧ u ∈ complSet S) (ptClosed c j))
    (hc_i' : cgChainPt c L hL (otherIdx i) j ⋖
      cgChainPt c L hL (otherIdx i) (x_seq (otherIdx i))) :
    Set.Icc (ptClosed c j) (cgChainPt c L hL i j) ⊆ complSet S ∨
      (x_seq (otherIdx i) ∈ (cgChainPt c L hL i j : Set X) ∧
        Set.Icc (ptClosed c j) (cgChainPt c L hL (otherIdx i) j) ⊆ complSet S) := by
  let i' := otherIdx i; let C := cgChainPt c L hL; let P := ptClosed c
  by_cases hmem : x_seq i' ∈ (C i j : Set X)
  · refine (em (Set.Icc (P j) (C i j) ⊆ complSet S)).elim Or.inl fun hn ↦
      let ⟨c₁, hc1, hc1n⟩ := Set.not_subset.mp hn; Or.inr ⟨hmem, fun c₂ hc2 ↦
      not_mem_compl_of_inf_eq hjmax.prop.2 (by_contra fun h ↦ hc1n
        ((mem_complSet_iff S c₁).mpr h)) (le_antisymm (inf_comm c₁ c₂ ▸
        (inf_le_inf hc1.2 hc2.2).trans_eq (ptClosed_eq_inf_cgChainPt hL i j).symm)
        (le_inf hc2.1 hc1.1))⟩
  · obtain ⟨hS, huc⟩ := uniqueCover_ptClosed_mem_Icc_of_not_mem hL hc S hjmax hc_i'
      (show x_seq i' ∉ (C (otherIdx i') j : Set X) from (otherIdx_otherIdx i).symm ▸ hmem)
    exact Or.inl fun b ⟨hjb, hbi⟩ ↦ not_mem_compl_of_inf_eq hjmax.prop.2 hS (le_antisymm
      ((le_inf (inf_le_left.trans hbi) ((inf_ptClosed_le_uniqueCover hc fun hle ↦ hmem
        ((ptClosed_le_iff c (x_seq i') _).mp (hle.trans hbi))).trans huc.2)).trans_eq
        (ptClosed_eq_inf_cgChainPt hL i j).symm)
      (le_inf hjb (huc.1.trans (supIrred_ptClosed hc (x_seq i')).uniqueCover_covBy.le)))

/-- Lemma 6.5 (4): if `(j)` is maximal join-irreducible in `complSet S` and `C_k(j) ⋖ C_k(x_k)`
for `x₀ ≠ x₁`, then for some `i : Fin 2`, `C_{i'}(x_i) < C_{i'}(j)`, `[(j), C_i(j)] ⊆ complSet S`,
and `[(j), C_i(j)]ᶜ` is a maximal sublattice. -/
theorem maxji3 [Finite X] (hc : c.IsConvexGeometry) (S : Sublattice c.Closeds)
    {j : X} {x_seq : Fin 2 → X}
    (hjmax : Maximal (fun u : c.Closeds ↦ SupIrred u ∧ u ∈ complSet S) (ptClosed c j))
    (hne : x_seq 0 ≠ x_seq 1)
    (hcov : ∀ k : Fin 2, cgChainPt c L hL k j ⋖ cgChainPt c L hL k (x_seq k)) :
    ∃ i : Fin 2, cgChainPt c L hL (otherIdx i) (x_seq i) < cgChainPt c L hL (otherIdx i) j ∧
      Set.Icc (ptClosed c j) (cgChainPt c L hL i j) ⊆ complSet S ∧
      ∃ hsub : IsSublattice (Set.Icc (ptClosed c j) (cgChainPt c L hL i j))ᶜ,
        IsMaximalSublattice (Sublattice.ofIsSublattice _ hsub) :=
  let ⟨i, hmem⟩ : ∃ i : Fin 2, x_seq i ∈ (cgChainPt c L hL (otherIdx i) j : Set X) :=
    (maxji_comparable hL hc S hjmax (hcov 0) (hcov 1) hne).elim (⟨0, ·⟩) (⟨1, ·⟩)
  let ⟨k, hk, hs⟩ : ∃ k : Fin 2, x_seq k ∈ (cgChainPt c L hL (otherIdx k) j : Set X) ∧
      Set.Icc (ptClosed c j) (cgChainPt c L hL k j) ⊆ complSet S :=
    (maxji2 hL hc S hjmax (hcov (otherIdx i))).elim (fun h ↦ ⟨i, hmem, h⟩)
      fun ⟨hmem', h⟩ ↦ ⟨otherIdx i, (otherIdx_otherIdx i).symm ▸ hmem', h⟩
  ⟨k, lt_of_le_of_ne ((cgChainPt_le_cgChainPt_iff c L hL (otherIdx k) _ j).mpr
    ((mem_cgChainPt_iff c L hL (otherIdx k) j _).mp hk)) fun heq ↦
      (hcov k).lt.ne (congrArg (cgChainPt c L hL k) ((cgChainPt_inj c L hL).mp heq).symm),
    hs, theyarecomps_2_isSublattice hL (hcov k) hk, theyarecomps_2 hL (hcov k) hk⟩
end AllFourSect6Lemmas
end Papers.arxiv_2507_22682
