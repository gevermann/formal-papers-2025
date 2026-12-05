module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Hayden Pecoraro, "New examples in
   the study of selectively separable spaces", arXiv:2509.22590,
   https://arxiv.org/abs/2509.22590. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22590.BranchSelection

/-!
# Length-$\mathfrak{b}$ Recursive Clopen Basis Construction on $\mathbb{Q}$

Unconditional ZFC recursive construction of the increasing chain of clopen bases
$\{\tau_\alpha : \alpha < \mathfrak{b}\}$ on $\mathbb{Q}$, elementary submodels
$\{M_\alpha : \alpha < \mathfrak{b}\}$ of $H(\mathfrak{c}^+)$, dominating functions
$\{\hat{f}_{\delta_\beta} : \beta < \mathfrak{b}\}$, branches
$\{\rho_\beta : \beta < \mathfrak{b}\} \subset 2^\omega$, and limit topology
$\tau_{\mathfrak{b}} = \bigcup_{\alpha < \mathfrak{b}} \tau_\alpha$, shared by Theorem 1 and
Theorem 3 ($\mathfrak{p} = \mathfrak{b}$) of Dow and Pecoraro
(`arXiv:2509.22590`).

## Main declarations

- `Papers.arxiv_2509_22590.BIdx`, `Papers.arxiv_2509_22590.M_stage`,
  `Papers.arxiv_2509_22590.tau_stage`, `Papers.arxiv_2509_22590.fHat_stage`,
  `Papers.arxiv_2509_22590.rho_stage`, `Papers.arxiv_2509_22590.badBranch_stage`,
  `Papers.arxiv_2509_22590.tau_b`.
- `Papers.arxiv_2509_22590.isClopenBasis_tau_b`, `Papers.arxiv_2509_22590.tau0_sub_tau_b`,
  `Papers.arxiv_2509_22590.not_isHSeparableSpace_tau_b`,
  `Papers.arxiv_2509_22590.piWeight_tau_b_eq`.
- `Papers.arxiv_2509_22590.ringRule_inductive`,
  `Papers.arxiv_2509_22590.unboundedFam_eventually_le_fHat_stage`,
  `Papers.arxiv_2509_22590.exists_chain_or_antichain_subseq`.

## Source correspondence

`Hseparable.tex`: recursive construction (lines 640–736 and
907–996), non-$H$-separability via Lemma `\label{notH}`, and branch/chain extraction.

## Formalization Notes

None.
-/

open Filter TopologicalSpace
open scoped Cardinal Function Topology

namespace Papers.arxiv_2509_22590

public section

/-! ### ZFC encodings, continuous elementary chains, and pair reflection -/

/-- Cardinal bound $\Theta = \mathfrak{c}^+$ for $H(\mathfrak{c}^+)$. -/
@[expose]
noncomputable def thetaCard : Cardinal.{0} :=
  Order.succ Cardinal.continuum

theorem aleph0_lt_thetaCard : Cardinal.aleph0 < thetaCard :=
  Cardinal.aleph0_lt_continuum.trans (Order.lt_succ Cardinal.continuum)

theorem isRegular_thetaCard : thetaCard.IsRegular :=
  Cardinal.isRegular_succ Cardinal.aleph0_le_continuum

private noncomputable def modelSeqs (M : ZFSet.{0}) : Set (ℕ → ℕ) :=
  {f : ℕ → ℕ | seqToZF f ∈ M}

private lemma card_modelSeqs_lt_boundingNumber {M : ZFSet.{0}}
    (hM : M.card < Cardinal.boundingNumber) :
    #(modelSeqs M) < Cardinal.boundingNumber := by
  have hle : Cardinal.lift.{1, 0} #(modelSeqs M) ≤ Cardinal.lift.{1, 1} #M :=
    (@Cardinal.lift_mk_le.{1, 0} (modelSeqs M) M).mpr
      ⟨⟨fun f ↦ ⟨seqToZF f.1, f.2⟩,
        fun _ _ h ↦ Subtype.ext (seqToZF_injective (Subtype.mk.inj h))⟩⟩
  rw [Cardinal.lift_id, ZFSet.cardinalMk_coe_sort] at hle
  exact (Cardinal.lift_le.mp hle).trans_lt hM

/-- Canonical ZFC encoding of a binary branch $\rho \in 2^\omega$ as its graph inside
$\omega \times 2$. -/
noncomputable def branchToZF (ρ : ℕ → Bool) : ZFSet.{0} :=
  ZFSet.range fun n : ℕ ↦ ZFSet.pair (natToZF n) (natToZF (if ρ n then 1 else 0))

private lemma pair_natToZF_mem_branchToZF_iff {ρ : ℕ → Bool} {n : ℕ} {b : Bool} :
    ZFSet.pair (natToZF n) (natToZF (if b then 1 else 0)) ∈ branchToZF ρ ↔ ρ n = b := by
  simp only [branchToZF, ZFSet.mem_range]
  constructor
  · rintro ⟨k, hpair⟩
    have hk : k = n := natToZF_injective (ZFSet.pair_inj.mp hpair).1
    subst hk
    have hval := natToZF_injective (ZFSet.pair_inj.mp hpair).2
    cases hρ : ρ k <;> cases b <;> simp [hρ] at hval ⊢
  · rintro rfl
    exact ⟨n, rfl⟩

theorem branchToZF_injective : Function.Injective branchToZF := by
  intro ρ₁ ρ₂ h
  ext n
  have h1 := pair_natToZF_mem_branchToZF_iff (ρ := ρ₁) (n := n) (b := ρ₂ n)
  rw [h, pair_natToZF_mem_branchToZF_iff] at h1
  exact h1.mp rfl

private lemma natToZF_mem_hereditarilyLt (n : ℕ) :
    natToZF n ∈ ZFSet.hereditarilyLt thetaCard := by
  have hpair : ZFSet.pair (natToZF 0) (natToZF n) ∈ seqToZF (fun _ ↦ n) :=
    pair_natToZF_mem_seqToZF_iff.mpr rfl
  have htr := ZFSet.isTransitive_hereditarilyLt thetaCard
  have hpH := htr.mem_trans hpair (seqToZF_mem_hereditarilyLt aleph0_lt_thetaCard (fun _ ↦ n))
  exact htr.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl))
    (htr.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) hpH)

private lemma upair_mem_hereditarilyLt {a b : ZFSet.{0}}
    (ha : a ∈ ZFSet.hereditarilyLt thetaCard) (hb : b ∈ ZFSet.hereditarilyLt thetaCard) :
    ({a, b} : ZFSet.{0}) ∈ ZFSet.hereditarilyLt thetaCard := by
  refine ZFSet.mem_hereditarilyLt_of_subset_of_card_lt isRegular_thetaCard ?_ ?_
  · intro w hw
    rw [ZFSet.mem_pair] at hw
    exact hw.elim (· ▸ ha) (· ▸ hb)
  · have hle : ({a, b} : ZFSet.{0}).card ≤ ({b} : ZFSet.{0}).card + 1 :=
      ZFSet.card_insert_le
    rw [ZFSet.card_singleton] at hle
    exact hle.trans_lt (by
      have h2 : ((1 : Cardinal.{0}) + 1) < Cardinal.aleph0 := by norm_num
      exact h2.trans aleph0_lt_thetaCard)

private lemma singleton_mem_hereditarilyLt {a : ZFSet.{0}}
    (ha : a ∈ ZFSet.hereditarilyLt thetaCard) :
    ({a} : ZFSet.{0}) ∈ ZFSet.hereditarilyLt thetaCard := by
  have heq : ({a, a} : ZFSet.{0}) = {a} := ZFSet.ext fun z ↦ by simp
  exact heq ▸ upair_mem_hereditarilyLt ha ha

theorem pair_mem_hereditarilyLt {a b : ZFSet.{0}}
    (ha : a ∈ ZFSet.hereditarilyLt thetaCard) (hb : b ∈ ZFSet.hereditarilyLt thetaCard) :
    ZFSet.pair a b ∈ ZFSet.hereditarilyLt thetaCard := by
  rw [ZFSet.pair]
  exact upair_mem_hereditarilyLt (singleton_mem_hereditarilyLt ha) (upair_mem_hereditarilyLt ha hb)

theorem branchToZF_mem_hereditarilyLt (ρ : ℕ → Bool) :
    branchToZF ρ ∈ ZFSet.hereditarilyLt thetaCard := by
  refine ZFSet.mem_hereditarilyLt_of_subset_of_card_lt isRegular_thetaCard ?_ ?_
  · intro z hz
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
    exact pair_mem_hereditarilyLt (natToZF_mem_hereditarilyLt n) (natToZF_mem_hereditarilyLt _)
  · have hle : (branchToZF ρ).card ≤ Cardinal.aleph0 := by
      have h1 : (branchToZF ρ).card ≤ #ℕ :=
        Cardinal.lift_le.mp ZFSet.lift_card_range_le.{0, 0}
      simpa using h1
    exact hle.trans_lt aleph0_lt_thetaCard

theorem ord_toZFSet_mem_hereditarilyLt {γ : Ordinal.{0}}
    (hγ : γ < Cardinal.boundingNumber.ord) :
    γ.toZFSet ∈ ZFSet.hereditarilyLt thetaCard := by
  rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet]
  exact ((Cardinal.lt_ord.mp hγ).trans_le Cardinal.boundingNumber_le_continuum).trans
    (Order.lt_succ Cardinal.continuum)

/-- Image of a `Small.{0}` index type inside `ZFSet.{0}`. -/
noncomputable def zfRangeSmall {ι : Type*} [Small.{0} ι] (g : ι → ZFSet.{0}) :
    ZFSet.{0} :=
  ZFSet.range fun i : Shrink.{0} ι ↦ g ((equivShrink ι).symm i)

theorem mem_zfRangeSmall_iff {ι : Type*} [Small.{0} ι] {g : ι → ZFSet.{0}}
    {z : ZFSet.{0}} :
    z ∈ zfRangeSmall g ↔ ∃ i : ι, g i = z := by
  simp only [zfRangeSmall, ZFSet.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(equivShrink ι).symm i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨equivShrink ι i, by simp⟩

theorem card_shrink_eq_of_mk_eq {ι : Type 1} [Small.{0} ι] {κ : Cardinal.{0}}
    (hι : #ι = Cardinal.lift.{1, 0} κ) :
    #(Shrink.{0} ι) = κ := by
  have h1 : Cardinal.lift.{1, 0} #(Shrink.{0} ι) = Cardinal.lift.{1, 0} κ := by
    calc Cardinal.lift.{1, 0} #(Shrink.{0} ι)
        = #(ULift.{1, 0} (Shrink.{0} ι)) := (Cardinal.mk_uLift _).symm
      _ = #ι := Cardinal.mk_congr (Equiv.ulift.trans (equivShrink ι).symm)
      _ = Cardinal.lift.{1, 0} κ := hι
  exact Cardinal.lift_injective h1

theorem card_shrink_le_of_mk_le {ι : Type 1} [Small.{0} ι] {κ : Cardinal.{0}}
    (hι : #ι ≤ Cardinal.lift.{1, 0} κ) :
    #(Shrink.{0} ι) ≤ κ := by
  rw [← Cardinal.lift_le.{1, 0}, ← Cardinal.mk_uLift]
  exact (Cardinal.mk_congr (Equiv.ulift.trans (equivShrink ι).symm)).trans_le hι

theorem zfRangeSmall_mem_hereditarilyLt {ι : Type*} [Small.{0} ι] {g : ι → ZFSet.{0}}
    (hcard : #(Shrink.{0} ι) ≤ Cardinal.continuum)
    (hmem : ∀ i : ι, g i ∈ ZFSet.hereditarilyLt thetaCard) :
    zfRangeSmall g ∈ ZFSet.hereditarilyLt thetaCard := by
  refine ZFSet.mem_hereditarilyLt_of_subset_of_card_lt isRegular_thetaCard ?_ ?_
  · intro z hz
    obtain ⟨i, rfl⟩ := mem_zfRangeSmall_iff.mp hz
    exact hmem i
  · have hle : (zfRangeSmall g).card ≤ #(Shrink.{0} ι) :=
      Cardinal.lift_le.mp ZFSet.lift_card_range_le.{0, 0}
    exact (hle.trans hcard).trans_lt (Order.lt_succ Cardinal.continuum)

private lemma exists_branchToZF_notMem {M : ZFSet.{0}} (hM : M.card < Cardinal.continuum) :
    ∃ ρ : ℕ → Bool, branchToZF ρ ∉ M := by
  by_contra! hall
  have hle : Cardinal.lift.{1, 0} #(ℕ → Bool) ≤ Cardinal.lift.{1, 1} #M :=
    (@Cardinal.lift_mk_le.{1, 0} (ℕ → Bool) M).mpr
      ⟨⟨fun ρ ↦ ⟨branchToZF ρ, hall ρ⟩,
        fun _ _ h ↦ branchToZF_injective (Subtype.mk.inj h)⟩⟩
  have hcont : #(ℕ → Bool) = Cardinal.continuum := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_denumerable ℕ,
      Cardinal.lift_id, Cardinal.lift_id]
    rfl
  rw [hcont, Cardinal.lift_id, ZFSet.cardinalMk_coe_sort] at hle
  exact not_lt_of_ge (Cardinal.lift_le.mp hle) hM

private def strictMonoDomSeq (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (f 0 + 1) fun n prev ↦ max (prev + 1) (f (n + 1) + 1)

private lemma le_strictMonoDomSeq (f : ℕ → ℕ) (n : ℕ) : f n ≤ strictMonoDomSeq f n := by
  cases n with
  | zero => exact Nat.le_succ (f 0)
  | succ m => exact (Nat.le_succ _).trans (le_max_right _ _)

private lemma strictMono_strictMonoDomSeq (f : ℕ → ℕ) : StrictMono (strictMonoDomSeq f) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma exists_strictMono_dominating_model {M : ZFSet.{0}}
    (hM : M.card < Cardinal.boundingNumber) (f0 : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ f0 ≤ f ∧ ∀ g ∈ modelSeqs M, g ≤ᶠ[atTop] f := by
  have hcard : #(modelSeqs M) < Cardinal.lift.{0} Cardinal.boundingNumber := by
    rw [Cardinal.lift_id]
    exact card_modelSeqs_lt_boundingNumber hM
  obtain ⟨g0, hg0⟩ :=
    Cardinal.exists_eventually_le_of_mk_lt_boundingNumber (fun g : modelSeqs M ↦ g.1) hcard
  let base : ℕ → ℕ := fun n ↦ max (f0 n) (g0 n)
  refine ⟨strictMonoDomSeq base, strictMono_strictMonoDomSeq base,
    fun n ↦ (le_max_left _ _).trans (le_strictMonoDomSeq base n), fun g hg ↦ ?_⟩
  filter_upwards [hg0 ⟨g, hg⟩] with n hn
  exact hn.trans ((le_max_right _ _).trans (le_strictMonoDomSeq base n))

theorem isElementarySubmodel_sUnion_Iio {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    {M : Ordinal.{0} → ZFSet.{0}}
    (helem : ∀ β < α, ZFSet.IsElementarySubmodel (M β) (ZFSet.hereditarilyLt thetaCard))
    (hmono : ∀ β₁ β₂, β₁ ≤ β₂ → β₂ < α → M β₁ ⊆ M β₂) :
    ZFSet.IsElementarySubmodel
      (ZFSet.sUnion (ZFSet.range fun i : Set.Iio α ↦ M i.1))
      (ZFSet.hereditarilyLt thetaCard) := by
  let U : ZFSet.{0} := ZFSet.sUnion (ZFSet.range fun i : Set.Iio α ↦ M i.1)
  have hmemU : ∀ z : ZFSet.{0}, z ∈ U ↔ ∃ β < α, z ∈ M β := by
    intro z
    simp only [U, ZFSet.mem_sUnion, ZFSet.mem_range, Subtype.exists, Set.mem_Iio,
      exists_prop, exists_exists_and_eq_and]
  have hU_sub : U ⊆ ZFSet.hereditarilyLt thetaCard := fun z hz ↦ by
    obtain ⟨β, hβα, hβ⟩ := (hmemU z).mp hz
    exact (helem β hβα).subset hβ
  refine ZFSet.isElementarySubmodel_iff.mpr
    ⟨hU_sub, FirstOrder.Language.Substructure.isElementary_of_exists _ fun k φ x a hφ ↦ ?_⟩
  have hex : ∀ j : Fin k, ∃ β < α, (x j : ZFSet.{0}) ∈ M β := fun j ↦
    (hmemU (x j : ZFSet.{0})).mp (ZFSet.mem_submodelSubstructure_iff.mp (x j).2)
  choose βs hβs_lt hβs_mem using hex
  have hex_top : ∃ γ < α, ∀ j : Fin k, βs j ≤ γ := by
    cases k with
    | zero => exact ⟨0, hα.pos, fun j ↦ Fin.elim0 j⟩
    | succ m =>
      refine ⟨Finset.univ.sup' Finset.univ_nonempty βs, ?_,
        fun j ↦ Finset.le_sup' βs (Finset.mem_univ j)⟩
      rw [Finset.sup'_lt_iff]
      exact fun j _ ↦ hβs_lt j
  obtain ⟨γ, hγα, hleγ⟩ := hex_top
  let E := (helem γ hγα).toElementarySubstructure
  let xE : Fin k → E := fun j ↦ ⟨(x j).1, hmono (βs j) γ (hleγ j) hγα (hβs_mem j)⟩
  have hx_eq : E.subtype ∘ xE =
      ((↑) : ZFSet.submodelSubstructure (ZFSet.hereditarilyLt thetaCard) U →
        (ZFSet.hereditarilyLt thetaCard).toSubstructure) ∘ x := rfl
  have hexM : φ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xE) :=
    FirstOrder.Language.BoundedFormula.realize_ex.mpr ⟨a, by
      rw [hx_eq]; rwa [Subsingleton.elim (E.subtype ∘ Empty.elim) default]⟩
  obtain ⟨c, hc⟩ := FirstOrder.Language.BoundedFormula.realize_ex.mp
    ((E.subtype.map_boundedFormula φ.ex Empty.elim xE).mp hexM)
  have hcM := (E.subtype.map_boundedFormula φ Empty.elim (Fin.snoc xE c)).mpr hc
  rw [Fin.comp_snoc, hx_eq] at hcM
  have hcU : (c.1 : ZFSet.{0}) ∈ U := (hmemU (c.1 : ZFSet.{0})).mpr ⟨γ, hγα, c.2⟩
  exact ⟨⟨c.1, hcU⟩, by rwa [Subsingleton.elim default (E.subtype ∘ Empty.elim)]⟩

private lemma definable_pair_mem {ℰ : ZFSet.{0}} :
    (ZFSet.submodelSubstructure (ZFSet.hereditarilyLt thetaCard) ℰ :
      Set (ZFSet.hereditarilyLt thetaCard).toSubstructure).Definable
      FirstOrder.Language.setTheory
      {v : Fin 3 → (ZFSet.hereditarilyLt thetaCard).toSubstructure |
        ZFSet.pair (v 0).1 (v 1).1 ∈ (v 2).1} := by
  let H := ZFSet.hereditarilyLt thetaCard
  let A := ZFSet.submodelSubstructure H ℰ
  have htr := ZFSet.isTransitive_hereditarilyLt thetaCard
  have hupair : (A : Set H.toSubstructure).Definable FirstOrder.Language.setTheory
      {w : Fin 3 → H.toSubstructure | (w 2).1 = ({(w 0).1, (w 1).1} : ZFSet.{0})} := by
    refine ZFSet.definable_of_iff (fun w ↦ ?_) (ZFSet.definable_and
      (ZFSet.definable_ball_mem 2
        (ZFSet.definable_or
          (ZFSet.definable_coe_eq (Fin.last 3) 0)
          (ZFSet.definable_coe_eq (Fin.last 3) 1)))
      (ZFSet.definable_and (ZFSet.definable_mem 0 2) (ZFSet.definable_mem 1 2)))
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_pair]
        exact ⟨fun hz ↦ h1 z hz, fun hz ↦ hz.elim (· ▸ h2) (· ▸ h3)⟩
    · intro h
      refine ⟨fun z hz ↦ ZFSet.mem_pair.mp (h ▸ hz), ?_, ?_⟩
      · rw [h, ZFSet.mem_pair]; exact Or.inl rfl
      · rw [h, ZFSet.mem_pair]; exact Or.inr rfl
  let idx2 : Fin 3 → Fin 6 := Fin.cases 0 (Fin.cases 0 (fun _ ↦ 3))
  let idx3 : Fin 3 → Fin 6 := Fin.cases 0 (Fin.cases 1 (fun _ ↦ 4))
  let idxPair : Fin 3 → Fin 6 := Fin.cases 3 (Fin.cases 4 (fun _ ↦ 5))
  refine ZFSet.definable_of_iff (fun v ↦ ?_)
    (ZFSet.definable_exists (ZFSet.definable_exists (ZFSet.definable_exists
      (ZFSet.definable_and (hupair.preimage_comp idx2)
        (ZFSet.definable_and (hupair.preimage_comp idx3)
          (ZFSet.definable_and (hupair.preimage_comp idxPair)
            (ZFSet.definable_mem 5 2)))))))
  dsimp only [Set.mem_ofPred_eq, Function.comp_apply, idx2, idx3, idxPair]
  constructor
  · rintro ⟨u, up, p, hu, hup, hp, hp2⟩
    change u.1 = {(v 0).1, (v 0).1} at hu
    change up.1 = {(v 0).1, (v 1).1} at hup
    change p.1 = {u.1, up.1} at hp
    change p.1 ∈ (v 2).1 at hp2
    have hsing : ({(v 0).1, (v 0).1} : ZFSet.{0}) = {(v 0).1} := ZFSet.ext fun z ↦ by simp
    have heq : p.1 = ZFSet.pair (v 0).1 (v 1).1 := by rw [hp, hu, hup, hsing]; rfl
    rwa [← heq]
  · intro hmem
    have hpH : ZFSet.pair (v 0).1 (v 1).1 ∈ H := htr.mem_trans hmem (v 2).2
    have hsing : ({(v 0).1, (v 0).1} : ZFSet.{0}) = {(v 0).1} := ZFSet.ext fun z ↦ by simp
    have hsingH : ({(v 0).1} : ZFSet.{0}) ∈ H :=
      htr.mem_trans (ZFSet.mem_pair.mpr (Or.inl rfl)) hpH
    have hupH : ({(v 0).1, (v 1).1} : ZFSet.{0}) ∈ H :=
      htr.mem_trans (ZFSet.mem_pair.mpr (Or.inr rfl)) hpH
    exact ⟨⟨{(v 0).1}, hsingH⟩, ⟨{(v 0).1, (v 1).1}, hupH⟩,
      ⟨ZFSet.pair (v 0).1 (v 1).1, hpH⟩, hsing.symm, rfl, rfl, hmem⟩

theorem exists_snd_of_pair_mem {ℰ Γ a : ZFSet.{0}}
    (hℰ : ZFSet.IsElementarySubmodel ℰ (ZFSet.hereditarilyLt thetaCard))
    (hΓ : Γ ∈ ℰ) (ha : a ∈ ℰ)
    (hex : ∃ b ∈ ZFSet.hereditarilyLt thetaCard, ZFSet.pair a b ∈ Γ) :
    ∃ b ∈ ℰ, ZFSet.pair a b ∈ Γ := by
  let H := ZFSet.hereditarilyLt thetaCard
  let A := ZFSet.submodelSubstructure H ℰ
  have haH : a ∈ H := hℰ.subset ha
  have hΓH : Γ ∈ H := hℰ.subset hΓ
  let D : Set H.toSubstructure := {z : H.toSubstructure | ZFSet.pair a z.1 ∈ Γ}
  have hdef : (A : Set H.toSubstructure).Definable₁ FirstOrder.Language.setTheory D := by
    refine ZFSet.definable_of_iff (fun v ↦ ?_)
      (ZFSet.definable_exists (ZFSet.definable_exists
        (ZFSet.definable_and (ZFSet.definable_coe_eq_const 1 haH ha)
          (ZFSet.definable_and (ZFSet.definable_coe_eq_const 2 hΓH hΓ)
            (definable_pair_mem.preimage_comp (Fin.cases 1 (Fin.cases 0 (fun _ ↦ 2))))))))
    dsimp only [D, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨xa, xΓ, hxa, hxΓ, hmem⟩
      change xa.1 = a at hxa; change xΓ.1 = Γ at hxΓ
      change ZFSet.pair xa.1 (v 0).1 ∈ xΓ.1 at hmem
      rwa [hxa, hxΓ] at hmem
    · intro hmem
      exact ⟨⟨a, haH⟩, ⟨Γ, hΓH⟩, rfl, rfl, hmem⟩
  obtain ⟨b, hbH, hpair⟩ := hex
  obtain ⟨z, hzℰ, _, hzD⟩ := hℰ.exists_mem_of_definable₁ hdef ⟨⟨b, hbH⟩, hpair⟩
  exact ⟨z, hzℰ, hzD⟩

/-! ### Recursive construction of $(M_\alpha, \tau_\alpha, \hat{f}_{\delta_\beta},
\rho_\beta)$ -/

/-- Ordinal index subtype $\{\alpha : \alpha < \mathfrak{b}\}$. -/
abbrev BIdx := {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord}

theorem mk_BIdx : #BIdx = Cardinal.lift.{1, 0} Cardinal.boundingNumber := by
  change #(Set.Iio Cardinal.boundingNumber.ord) = _
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]

scoped instance instSmallBIdx : Small.{0} BIdx := by
  obtain ⟨ℬ, _, hℬ_card⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq_boundingNumber
  have hcard : #(ULift.{1, 0} ℬ) = #BIdx := by rw [Cardinal.mk_uLift, hℬ_card, mk_BIdx]
  exact ⟨ℬ, ⟨(Equiv.ulift.symm.trans (Classical.choice (Cardinal.eq.mp hcard))).symm⟩⟩

theorem mk_shrink_BIdx_le_continuum : #(Shrink.{0} BIdx) ≤ Cardinal.continuum :=
  (card_shrink_eq_of_mk_eq mk_BIdx).le.trans Cardinal.boundingNumber_le_continuum

private lemma small_Iio_of_lt_ord {α : Ordinal.{0}} (hα : α < Cardinal.boundingNumber.ord) :
    Small.{0} (Set.Iio α) :=
  small_of_injective (f := fun i : Set.Iio α ↦ (⟨i.1, i.2.trans hα⟩ : BIdx))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma iSup_card_Iio_lt_boundingNumber {α : Ordinal.{0}}
    (hα : α < Cardinal.boundingNumber.ord) (f : Set.Iio α → Cardinal.{0})
    (hf : ∀ i : Set.Iio α, f i < Cardinal.boundingNumber) :
    (⨆ i : Set.Iio α, f i) < Cardinal.boundingNumber := by
  let _ : Small.{0} (Set.Iio α) := small_Iio_of_lt_ord hα
  let g : Shrink.{0} (Set.Iio α) → Cardinal.{0} := fun s ↦ f ((equivShrink (Set.Iio α)).symm s)
  have hb_f : BddAbove (Set.range f) :=
    ⟨Cardinal.boundingNumber, Set.forall_mem_range.mpr fun i ↦ (hf i).le⟩
  have hb_g : BddAbove (Set.range g) :=
    ⟨Cardinal.boundingNumber, Set.forall_mem_range.mpr fun s ↦ (hf _).le⟩
  have heq : (⨆ i : Set.Iio α, f i) = ⨆ s : Shrink.{0} (Set.Iio α), g s :=
    le_antisymm
      (ciSup_le' fun i ↦ by simpa [g] using le_ciSup hb_g (equivShrink (Set.Iio α) i))
      (ciSup_le' fun s ↦ le_ciSup hb_f ((equivShrink (Set.Iio α)).symm s))
  rw [heq]
  refine Cardinal.iSup_lt_of_lt_cof_ord ?_ (fun s ↦ hf _)
  rw [isRegular_boundingNumber.cof_ord, card_shrink_eq_of_mk_eq (Ordinal.cardinalMk_Iio α)]
  exact Cardinal.lt_ord.mp hα

private lemma iSup_ord_Iio_lt_boundingNumber {α : Ordinal.{0}}
    (hα : α < Cardinal.boundingNumber.ord) (f : Set.Iio α → Ordinal.{0})
    (hf : ∀ i : Set.Iio α, f i < Cardinal.boundingNumber.ord) :
    (⨆ i : Set.Iio α, f i) < Cardinal.boundingNumber.ord := by
  let _ : Small.{0} (Set.Iio α) := small_Iio_of_lt_ord hα
  let g : Shrink.{0} (Set.Iio α) → Ordinal.{0} := fun s ↦ f ((equivShrink (Set.Iio α)).symm s)
  have hb_f : BddAbove (Set.range f) :=
    ⟨Cardinal.boundingNumber.ord, Set.forall_mem_range.mpr fun i ↦ (hf i).le⟩
  have hb_g : BddAbove (Set.range g) :=
    ⟨Cardinal.boundingNumber.ord, Set.forall_mem_range.mpr fun s ↦ (hf _).le⟩
  have heq : (⨆ i : Set.Iio α, f i) = ⨆ s : Shrink.{0} (Set.Iio α), g s :=
    le_antisymm
      (ciSup_le' fun i ↦ by simpa [g] using le_ciSup hb_g (equivShrink (Set.Iio α) i))
      (ciSup_le' fun s ↦ le_ciSup hb_f ((equivShrink (Set.Iio α)).symm s))
  rw [heq]
  refine Ordinal.iSup_lt_of_lt_cof ?_ (fun s ↦ hf _)
  rw [isRegular_boundingNumber.cof_ord, card_shrink_eq_of_mk_eq (Ordinal.cardinalMk_Iio α)]
  exact Cardinal.lt_ord.mp hα

private noncomputable def seqQPart (q : ℚ) (t : List Bool) : Set ℚ :=
  Classical.choose (exists_seqConvergesIn_Q_part q t)

private lemma seqQPart_spec (q : ℚ) (t : List Bool) :
    seqQPart q t ⊆ Q_part t ∧ SeqConvergesIn tau0 (seqQPart q t) q :=
  Classical.choose_spec (exists_seqConvergesIn_Q_part q t)

private noncomputable def boundSeqQPart (q : ℚ) (t : List Bool) (n : ℕ) : ℕ := by
  classical
  have hfin : (seqQPart q t ∩ annulus q n).Finite :=
    ((seqConvergesIn_iff.mp (seqQPart_spec q t).2).2 (basicNbhd q (n + 1))
      (basicNbhd_mem_tau0 q (n + 1)) (mem_basicNbhd_self q (n + 1))).subset
      fun _ ⟨hxI, hx_ann⟩ ↦ ⟨hxI, (mem_annulus_iff.mp hx_ann).2⟩
  exact ((hfin.toFinset.image enumRat.symm).sup id) + 1

private noncomputable def gammaQPartBounds : ZFSet.{0} :=
  zfRangeSmall fun p : ℚ × List Bool ↦ seqToZF (boundSeqQPart p.1 p.2)

private lemma card_shrink_rat_listBool :
    #(Shrink.{0} (ℚ × List Bool)) ≤ Cardinal.aleph0 := by
  have heq : #(Shrink.{0} (ℚ × List Bool)) = #(ℚ × List Bool) :=
    Cardinal.mk_congr (equivShrink (ℚ × List Bool)).symm
  exact heq.le.trans Cardinal.mk_le_aleph0

private structure StageData where
  M : ZFSet.{0}
  τ : Set (Set ℚ)
  fHat : ℕ → ℕ
  ρ : ℕ → Bool

private def StagePrecond (d : StageData) : Prop :=
  ZFSet.IsElementarySubmodel d.M (ZFSet.hereditarilyLt thetaCard) ∧
  d.M.card < Cardinal.boundingNumber ∧
  IsClopenBasis d.τ ∧
  tau0 ⊆ d.τ ∧
  #d.τ < Cardinal.boundingNumber

private lemma stageZero_seed_props :
    gammaQPartBounds ⊆ ZFSet.hereditarilyLt thetaCard ∧
    gammaQPartBounds.card < Cardinal.boundingNumber := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := mem_zfRangeSmall_iff.mp hz
    exact seqToZF_mem_hereditarilyLt aleph0_lt_thetaCard _
  · have h2 : gammaQPartBounds.card ≤ Cardinal.aleph0 :=
      (Cardinal.lift_le.mp ZFSet.lift_card_range_le.{0, 0}).trans card_shrink_rat_listBool
    exact h2.trans_lt Cardinal.aleph0_lt_boundingNumber

private noncomputable def stageZero : StageData := by
  classical
  let M0 := Classical.choose (exists_elementarySubmodel_hereditarilyLt_continuum_succ
    isRegular_boundingNumber Cardinal.aleph0_lt_boundingNumber Cardinal.boundingNumber_le_continuum
    stageZero_seed_props.1 stageZero_seed_props.2)
  exact ⟨M0, tau0, fun _ ↦ 0, fun _ ↦ false⟩

private lemma stageZero_props :
    ZFSet.IsElementarySubmodel stageZero.M (ZFSet.hereditarilyLt thetaCard) ∧
    (∀ (q : ℚ) (t : List Bool), boundSeqQPart q t ∈ modelSeqs stageZero.M) ∧
    stageZero.M.card < Cardinal.boundingNumber ∧
    (∃ δ < Cardinal.boundingNumber.ord,
      ∀ γ < Cardinal.boundingNumber.ord, γ.toZFSet ∈ stageZero.M ↔ γ < δ) ∧
    stageZero.τ = tau0 := by
  classical
  have hspec := Classical.choose_spec (exists_elementarySubmodel_hereditarilyLt_continuum_succ
    isRegular_boundingNumber Cardinal.aleph0_lt_boundingNumber Cardinal.boundingNumber_le_continuum
    stageZero_seed_props.1 stageZero_seed_props.2)
  exact ⟨hspec.1, fun q t ↦ hspec.2.1 (mem_zfRangeSmall_iff.mpr ⟨(q, t), rfl⟩),
    hspec.2.2.1, hspec.2.2.2, rfl⟩

private lemma card_insert_six_lt_boundingNumber (a b c d e f : ZFSet.{0}) :
    (insert a (insert b (insert c (insert d (insert e ({f} : ZFSet.{0})))))).card <
      Cardinal.boundingNumber := by
  have c1 : (insert a (insert b (insert c (insert d (insert e ({f} : ZFSet.{0})))))).card ≤
      (insert b (insert c (insert d (insert e ({f} : ZFSet.{0}))))).card + 1 :=
    ZFSet.card_insert_le
  have c2 : (insert b (insert c (insert d (insert e ({f} : ZFSet.{0}))))).card ≤
      (insert c (insert d (insert e ({f} : ZFSet.{0})))).card + 1 :=
    ZFSet.card_insert_le
  have c3 : (insert c (insert d (insert e ({f} : ZFSet.{0})))).card ≤
      (insert d (insert e ({f} : ZFSet.{0}))).card + 1 :=
    ZFSet.card_insert_le
  have c4 : (insert d (insert e ({f} : ZFSet.{0}))).card ≤
      (insert e ({f} : ZFSet.{0})).card + 1 :=
    ZFSet.card_insert_le
  have c5 : (insert e ({f} : ZFSet.{0})).card ≤ ({f} : ZFSet.{0}).card + 1 :=
    ZFSet.card_insert_le
  rw [ZFSet.card_singleton] at c5
  have c4' : (insert d (insert e ({f} : ZFSet.{0}))).card ≤ (1 + 1 : Cardinal.{0}) + 1 :=
    c4.trans (by gcongr)
  have c3' : (insert c (insert d (insert e ({f} : ZFSet.{0})))).card ≤
      ((1 + 1 : Cardinal.{0}) + 1) + 1 :=
    c3.trans (by gcongr)
  have c2' : (insert b (insert c (insert d (insert e ({f} : ZFSet.{0}))))).card ≤
      (((1 + 1 : Cardinal.{0}) + 1) + 1) + 1 :=
    c2.trans (by gcongr)
  have hle : (insert a (insert b (insert c (insert d (insert e ({f} : ZFSet.{0})))))).card ≤
      ((((1 : Cardinal.{0}) + 1) + 1) + 1 + 1) + 1 :=
    c1.trans (by gcongr)
  have hlt : ((((1 : Cardinal.{0}) + 1) + 1) + 1 + 1) + 1 < Cardinal.aleph0 := by norm_num
  exact hle.trans_lt (hlt.trans Cardinal.aleph0_lt_boundingNumber)

private lemma shrink_nbhd_avoiding_finite {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ)
    (htau0 : tau0 ⊆ τ) {U₀ E : Set ℚ} {q : ℚ} (hU₀ : U₀ ∈ τ) (hqU₀ : q ∈ U₀)
    (hE : E.Finite) (hqE : q ∉ E) :
    ∃ U ∈ τ, q ∈ U ∧ U ⊆ U₀ ∧ Disjoint U E := by
  classical
  let _ : TopologicalSpace ℚ := basisTopology τ
  have ht2 : T2Space ℚ := hτ.t2Space_of_tau0_subset htau0
  have hsep : ∀ x ∈ E, ∃ Wx ∈ τ, q ∈ Wx ∧ x ∉ Wx := by
    intro x hxE
    have hxq : x ≠ q := fun h ↦ hqE (h ▸ hxE)
    obtain ⟨O₁, O₂, _, hO₂, hxO₁, hqO₂, hdisj⟩ := t2_separation hxq
    obtain ⟨Wx, hWx, hqWx, hsub⟩ :=
      @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
        ℚ (basisTopology τ) τ hτ.isTopologicalBasis q O₂ hqO₂ hO₂
    exact ⟨Wx, hWx, hqWx, fun hxW ↦ Set.disjoint_left.mp hdisj hxO₁ (hsub hxW)⟩
  choose Wx hWx_mem hqWx hxWx using hsep
  have hinter : ∀ t : Finset ℚ, ∃ Ut ∈ τ, q ∈ Ut ∧
      Ut ⊆ U₀ ∩ ⋂ x ∈ t, ⋂ hx : x ∈ E, Wx x hx := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨U₀, hU₀, hqU₀, by simp⟩
    | @insert a t' _ ih =>
      obtain ⟨Ut', hUt', hqUt', hsubUt'⟩ := ih
      by_cases ha : a ∈ E
      · have hopen : @IsOpen ℚ (basisTopology τ) (Ut' ∩ Wx a ha) :=
          (hτ.isOpen hUt').inter (hτ.isOpen (hWx_mem a ha))
        obtain ⟨Uins, hUins, hqUins, hsubUins⟩ :=
          @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
            ℚ (basisTopology τ) τ hτ.isTopologicalBasis q (Ut' ∩ Wx a ha) ⟨hqUt', hqWx a ha⟩ hopen
        refine ⟨Uins, hUins, hqUins, fun y hy ↦ ?_⟩
        have hy' := hsubUins hy
        have hyUt' := hsubUt' hy'.1
        refine ⟨hyUt'.1, ?_⟩
        simp only [Finset.mem_insert, Set.mem_iInter]
        intro x hxt hxE
        rcases hxt with rfl | hxt'
        · exact hy'.2
        · have hy_all := hyUt'.2; simp only [Set.mem_iInter] at hy_all; exact hy_all x hxt' hxE
      · refine ⟨Ut', hUt', hqUt', fun y hy ↦ ?_⟩
        have hyUt' := hsubUt' hy
        refine ⟨hyUt'.1, ?_⟩
        simp only [Finset.mem_insert, Set.mem_iInter]
        intro x hxt hxE
        rcases hxt with rfl | hxt'
        · exact (ha hxE).elim
        · have hy_all := hyUt'.2; simp only [Set.mem_iInter] at hy_all; exact hy_all x hxt' hxE
  obtain ⟨U, hU, hqU, hsubU⟩ := hinter hE.toFinset
  refine ⟨U, hU, hqU, fun y hy ↦ (hsubU hy).1, Set.disjoint_left.mpr fun y hyU hyE ↦ ?_⟩
  have h1 := (hsubU hyU).2
  simp only [Set.mem_iInter, hE.mem_toFinset] at h1
  exact hxWx y hyE (h1 y hyE hyE)

theorem not_mem_I_set_self (q : ℚ) (f : ℕ → ℕ) : q ∉ I_set q f := by
  rw [mem_I_set_iff]
  rintro ⟨n, h⟩
  rw [mem_I_slice_iff] at h
  exact (mem_annulus_iff.mp h.2).2 (mem_basicNbhd_self q (n + 1))

private structure StageSuccSpec (β : Ordinal.{0}) (hβ : β < Cardinal.boundingNumber.ord)
    (prev d : StageData) : Prop where
  elem : ZFSet.IsElementarySubmodel d.M (ZFSet.hereditarilyLt thetaCard)
  M_sub : prev.M ⊆ d.M
  M_mem : prev.M ∈ d.M
  beta_mem : β.toZFSet ∈ d.M
  beta1_mem : (β + 1).toZFSet ∈ d.M
  unb_mem : seqToZF (unboundedFam ⟨β, hβ⟩) ∈ d.M
  M_card : d.M.card < Cardinal.boundingNumber
  ord_iff : ∃ δ < Cardinal.boundingNumber.ord,
    ∀ γ < Cardinal.boundingNumber.ord, γ.toZFSet ∈ d.M ↔ γ < δ
  fHat_mono : StrictMono d.fHat
  fHat_ge_unb : ∀ δ : BIdx,
    (∀ γ < Cardinal.boundingNumber.ord, γ.toZFSet ∈ prev.M ↔ γ < δ.1) →
    unboundedFam δ ≤ d.fHat
  fHat_mem : seqToZF d.fHat ∈ d.M
  fHat_dom : ∀ g ∈ modelSeqs prev.M, g ≤ᶠ[atTop] d.fHat
  rho_mem : branchToZF d.ρ ∈ d.M
  rho_notMem : branchToZF d.ρ ∉ prev.M
  tau_basis : IsClopenBasis d.τ
  tau_sub : prev.τ ⊆ d.τ
  tau_card : #d.τ < Cardinal.boundingNumber
  B_sub_closed : ∀ B' : Set ℚ, B' ⊆ badBranchSet ⟨β, hβ⟩ d.ρ →
    @IsClosed ℚ (basisTopology d.τ) B'
  ring : ∀ q : ℚ, ∀ W ∈ d.τ, q ∈ W → ∃ U ∈ prev.τ, q ∈ U ∧
    (U ∩ I_set q d.fHat) \ W ⊆ badBranchSet ⟨β, hβ⟩ d.ρ

private lemma stageSucc_aux (β : Ordinal.{0}) (prev : StageData)
    (hβ : β < Cardinal.boundingNumber.ord) (hcond : StagePrecond prev)
    (hprev_ord : ∃ δ < Cardinal.boundingNumber.ord,
      ∀ γ < Cardinal.boundingNumber.ord, γ.toZFSet ∈ prev.M ↔ γ < δ) :
    ∃ d : StageData, StageSuccSpec β hβ prev d := by
  classical
  obtain ⟨hprev_elem, hprev_Mcard, hprev_τ, hprev_tau0, hprev_τcard⟩ := hcond
  have hlim := Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_boundingNumber.le
  have hβ1 : β + 1 < Cardinal.boundingNumber.ord := hlim.add_one_lt hβ
  let βIdx : BIdx := ⟨β, hβ⟩
  obtain ⟨δ_prev, hδ_lt, hδ_iff⟩ := hprev_ord
  obtain ⟨ρ_next, hρ_notMem⟩ :=
    exists_branchToZF_notMem (hprev_Mcard.trans_le Cardinal.boundingNumber_le_continuum)
  obtain ⟨fHat_next, hf_mono, hf_ge_unb, hf_dom⟩ :=
    exists_strictMono_dominating_model hprev_Mcard (unboundedFam ⟨δ_prev, hδ_lt⟩)
  let B : Set ℚ := badBranchSet βIdx ρ_next
  obtain ⟨f_ext, U, hf_ext_ge, hU_cov, hU_disj, _, _, hU_B_sub, _, _, hU_pos_ae, hU_zero_ae⟩ :=
    exists_extension_mainLemma hprev_τ hprev_tau0
      (ℐ := ∅) (by simp) (by simpa using hprev_τcard) fHat_next (B := B) (by simp)
      (A := ∅) (r := 0) (by simp)
  let τ_next : Set (Set ℚ) := extendBasis prev.τ U
  let extras : ZFSet.{0} :=
    insert prev.M (insert β.toZFSet (insert (β + 1).toZFSet
      (insert (seqToZF (unboundedFam βIdx))
        (insert (seqToZF fHat_next) {branchToZF ρ_next}))))
  let S_next : ZFSet.{0} := prev.M ∪ extras
  have hextras_sub : extras ⊆ ZFSet.hereditarilyLt thetaCard := by
    intro z hz
    simp only [extras, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ZFSet.mem_hereditarilyLt_of_subset_of_card_lt isRegular_thetaCard
        hprev_elem.subset (hprev_Mcard.trans_le
          (Cardinal.boundingNumber_le_continuum.trans_lt (Order.lt_succ _)).le)
    · exact ord_toZFSet_mem_hereditarilyLt hβ
    · exact ord_toZFSet_mem_hereditarilyLt hβ1
    · exact seqToZF_mem_hereditarilyLt aleph0_lt_thetaCard _
    · exact seqToZF_mem_hereditarilyLt aleph0_lt_thetaCard fHat_next
    · exact branchToZF_mem_hereditarilyLt ρ_next
  have hS_sub : S_next ⊆ ZFSet.hereditarilyLt thetaCard := fun z hz ↦ by
    rcases ZFSet.mem_union.mp hz with hzM | hzE
    · exact hprev_elem.subset hzM
    · exact hextras_sub hzE
  have hS_card : S_next.card < Cardinal.boundingNumber :=
    ZFSet.card_union_le.trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_lt_boundingNumber.le hprev_Mcard
        (card_insert_six_lt_boundingNumber _ _ _ _ _ _))
  obtain ⟨M_next, hM_elem, hS_M, hM_card, hM_ord⟩ :=
    exists_elementarySubmodel_hereditarilyLt_continuum_succ
      isRegular_boundingNumber Cardinal.aleph0_lt_boundingNumber
      Cardinal.boundingNumber_le_continuum hS_sub hS_card
  have hτ_next : IsClopenBasis τ_next := hprev_τ.extendBasis hU_cov hU_disj
  have hτ_sub : prev.τ ⊆ τ_next := fun W hW ↦ mem_extendBasis_iff.mpr (Or.inl hW)
  have hτ_card : #τ_next < Cardinal.boundingNumber :=
    card_extendBasis_lt Cardinal.aleph0_lt_boundingNumber hprev_τcard
  have hB_closed : ∀ B' ⊆ B, @IsClosed ℚ (basisTopology τ_next) B' := by
    intro B' hB'
    let _ : TopologicalSpace ℚ := basisTopology τ_next
    have ht2 : T2Space ℚ := hτ_next.t2Space_of_tau0_subset (hprev_tau0.trans hτ_sub)
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro q hqB'
    obtain ⟨n, hqn⟩ := Set.mem_iUnion.mp (hU_cov ▸ Set.mem_univ q)
    have hUn_mem : basicNbhd q 0 ∩ U n ∈ τ_next :=
      mem_extendBasis_iff.mpr
        (Or.inr ⟨basicNbhd q 0, hprev_tau0 (basicNbhd_mem_tau0 q 0), n, rfl⟩)
    have hfin : ((basicNbhd q 0 ∩ U n) ∩ B').Finite :=
      ((hU_B_sub n).finite).subset fun x hx ↦ ⟨hx.1.2, hB' hx.2⟩
    refine ⟨(basicNbhd q 0 ∩ U n) \ ((basicNbhd q 0 ∩ U n) ∩ B'),
      fun x hx hxB' ↦ hx.2 ⟨hx.1, hxB'⟩,
      (hτ_next.isOpen hUn_mem).sdiff hfin.isClosed,
      ⟨⟨mem_basicNbhd_self q 0, hqn⟩, fun hmem ↦ hqB' hmem.2⟩⟩
  have hring : ∀ q : ℚ, ∀ W ∈ τ_next, q ∈ W → ∃ U₀ ∈ prev.τ, q ∈ U₀ ∧
      (U₀ ∩ I_set q fHat_next) \ W ⊆ B := by
    intro q W hW hqW
    rcases mem_extendBasis_iff.mp hW with hW_old | ⟨V, hV_old, n, rfl⟩
    · exact ⟨W, hW_old, hqW, fun x hx ↦ (hx.2 hx.1.1).elim⟩
    · have hae_n : AlmostEq (U n ∩ I_set q f_ext) (I_set q f_ext \ B) := by
        rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
        · have hemp : seqClosureStep prev.τ ∅ = ∅ := by
            ext x; simp only [mem_seqClosureStep_iff, Set.mem_empty_iff_false, false_or,
              Set.subset_empty_iff, seqConvergesIn_iff]
            exact ⟨fun ⟨_, rfl, hinf, _⟩ ↦ hinf Set.finite_empty, False.elim⟩
          have h0 := hU_zero_ae q hqW.2
          rwa [hemp, Set.union_empty] at h0
        · exact hU_pos_ae n hn_pos q hqW.2
      have hE_fin : (I_set q fHat_next \ (U n ∪ B)).Finite := by
        refine (almostEq_iff.mp hae_n).2.subset fun x ⟨hxI, hxnot⟩ ↦ ?_
        have hx_ext : x ∈ I_set q f_ext := I_set_mono hf_ext_ge hxI
        exact ⟨⟨hx_ext, fun hxB ↦ hxnot (Or.inr hxB)⟩, fun hmem ↦ hxnot (Or.inl hmem.1)⟩
      obtain ⟨U₀, hU₀, hqU₀, hU₀V, hdisj⟩ := shrink_nbhd_avoiding_finite hprev_τ hprev_tau0
        hV_old hqW.1 hE_fin fun hmem ↦ not_mem_I_set_self q _ hmem.1
      refine ⟨U₀, hU₀, hqU₀, fun x ⟨⟨hxU₀, hxI⟩, hxnot⟩ ↦ ?_⟩
      by_contra hxB
      exact Set.disjoint_left.mp hdisj hxU₀
        ⟨hxI, fun hor ↦ hor.elim (fun hxUn ↦ hxnot ⟨hU₀V hxU₀, hxUn⟩) hxB⟩
  have hf_unb' : ∀ δ : BIdx,
      (∀ γ < Cardinal.boundingNumber.ord, γ.toZFSet ∈ prev.M ↔ γ < δ.1) →
      unboundedFam δ ≤ fHat_next := by
    intro δ hiff
    obtain rfl : δ = ⟨δ_prev, hδ_lt⟩ := Subtype.ext (le_antisymm
      (le_of_forall_lt fun γ hγδ ↦
        (hδ_iff γ (hγδ.trans δ.2)).mp ((hiff γ (hγδ.trans δ.2)).mpr hγδ))
      (le_of_forall_lt fun γ hγδ ↦
        (hiff γ (hγδ.trans hδ_lt)).mp ((hδ_iff γ (hγδ.trans hδ_lt)).mpr hγδ)))
    exact hf_ge_unb
  have hmem_S : ∀ z ∈ S_next, z ∈ M_next := fun _ hz ↦ hS_M hz
  refine ⟨⟨M_next, τ_next, fHat_next, ρ_next⟩,
    ⟨hM_elem, fun _ hz ↦ hmem_S _ (ZFSet.mem_union.mpr (Or.inl hz)),
     hmem_S _ (by simp [S_next, extras]),
     hmem_S _ (by simp [S_next, extras]),
     hmem_S _ (by simp [S_next, extras]),
     hmem_S _ (by simp [S_next, extras, βIdx]),
     hM_card, hM_ord, hf_mono, hf_unb',
     hmem_S _ (by simp [S_next, extras]),
     hf_dom,
     hmem_S _ (by simp [S_next, extras]),
     hρ_notMem, hτ_next, hτ_sub, hτ_card, hB_closed, hring⟩⟩

private noncomputable def stageSucc (β : Ordinal.{0}) (prev : StageData) : StageData := by
  classical
  by_cases h : ∃ (hβ : β < Cardinal.boundingNumber.ord), StagePrecond prev ∧
      (∃ δ < Cardinal.boundingNumber.ord,
        ∀ γ < Cardinal.boundingNumber.ord, γ.toZFSet ∈ prev.M ↔ γ < δ)
  · exact Classical.choose (stageSucc_aux β prev h.choose h.choose_spec.1 h.choose_spec.2)
  · exact prev

private noncomputable def stageLim (α : Ordinal.{0}) (_ : Order.IsSuccLimit α)
    (prev : ∀ β < α, StageData) : StageData :=
  ⟨ZFSet.sUnion (ZFSet.range fun i : Set.Iio α ↦ (prev i.1 i.2).M),
   ⋃ i : Set.Iio α, (prev i.1 i.2).τ, fun _ ↦ 0, fun _ ↦ false⟩

private noncomputable def stageRec (α : Ordinal.{0}) : StageData :=
  Ordinal.limitRecOn α stageZero stageSucc stageLim

/-- Elementary submodel $M_\alpha \prec H(\mathfrak{c}^+)$ at stage $\alpha < \mathfrak{b}$. -/
noncomputable def M_stage (α : BIdx) : ZFSet.{0} := (stageRec α.1).M

/-- Clopen basis $\tau_\alpha$ at stage $\alpha < \mathfrak{b}$. -/
noncomputable def tau_stage (α : BIdx) : Set (Set ℚ) := (stageRec α.1).τ

/-- Dominating function $\hat{f}_{\delta_\beta}$ at stage $\beta < \mathfrak{b}$. -/
noncomputable def fHat_stage (β : BIdx) : ℕ → ℕ := (stageRec (β.1 + 1)).fHat

/-- Branch $\rho_\beta \in 2^\omega$ avoided at stage $\beta < \mathfrak{b}$. -/
noncomputable def rho_stage (β : BIdx) : ℕ → Bool := (stageRec (β.1 + 1)).ρ

/-- Branch restriction set $B_\beta = B(\beta, \rho_\beta)$ at stage $\beta < \mathfrak{b}$. -/
noncomputable def badBranch_stage (β : BIdx) : Set ℚ :=
  badBranchSet β (rho_stage β)

theorem badBranch_stage_eq (β : BIdx) : badBranch_stage β = badBranchSet β (rho_stage β) := by
  rfl

private lemma stageRec_zero : stageRec 0 = stageZero := Ordinal.limitRecOn_zero _ _ _
private lemma stageRec_add_one (β : Ordinal.{0}) :
    stageRec (β + 1) = stageSucc β (stageRec β) := Ordinal.limitRecOn_add_one _ _ _ _
private lemma stageRec_limit {α : Ordinal.{0}} (hα : Order.IsSuccLimit α) :
    stageRec α = stageLim α hα (fun β _ ↦ stageRec β) := Ordinal.limitRecOn_limit _ _ _ _ hα

private lemma stageRec_inv (α : Ordinal.{0}) (hα : α < Cardinal.boundingNumber.ord) :
    StagePrecond (stageRec α) ∧
    (∀ γ ≤ α, (stageRec γ).M ⊆ (stageRec α).M ∧ (stageRec γ).τ ⊆ (stageRec α).τ) ∧
    (∃ δ < Cardinal.boundingNumber.ord,
      ∀ ξ < Cardinal.boundingNumber.ord, ξ.toZFSet ∈ (stageRec α).M ↔ ξ < δ) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [stageRec_zero]
    obtain ⟨helem, _, hcard, hord, hτ⟩ := stageZero_props
    refine ⟨⟨helem, hcard, hτ ▸ isClopenBasis_tau0, hτ ▸ Set.Subset.rfl, ?_⟩,
      fun γ hγ ↦ ?_, hord⟩
    · rw [hτ]
      exact (Cardinal.mk_le_aleph0_iff.mpr countable_tau0).trans_lt
        Cardinal.aleph0_lt_boundingNumber
    · obtain rfl : γ = 0 := nonpos_iff_eq_zero.mp hγ
      rw [stageRec_zero]; exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  | add_one β ih =>
    have hβ : β < Cardinal.boundingNumber.ord := (Order.lt_add_one_iff.mpr le_rfl).trans hα
    obtain ⟨hpre_β, hmono_β, hord_β⟩ := ih hβ
    have hex : ∃ (hβ' : β < Cardinal.boundingNumber.ord), StagePrecond (stageRec β) ∧
        (∃ δ < Cardinal.boundingNumber.ord,
          ∀ γ < Cardinal.boundingNumber.ord, γ.toZFSet ∈ (stageRec β).M ↔ γ < δ) :=
      ⟨hβ, hpre_β, hord_β⟩
    rw [stageRec_add_one]
    dsimp only [stageSucc]; simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec (stageSucc_aux β (stageRec β) hβ hpre_β hord_β)
    refine ⟨⟨hspec.elem, hspec.M_card, hspec.tau_basis,
      hpre_β.2.2.2.1.trans hspec.tau_sub, hspec.tau_card⟩, fun γ hγ ↦ ?_, hspec.ord_iff⟩
    rcases eq_or_lt_of_le hγ with rfl | hlt
    · rw [stageRec_add_one]; dsimp only [stageSucc]; simp only [hex, ↓reduceDIte]
      exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    · have hγβ : γ ≤ β := Order.lt_add_one_iff.mp hlt
      exact ⟨(hmono_β γ hγβ).1.trans hspec.M_sub, (hmono_β γ hγβ).2.trans hspec.tau_sub⟩
  | limit α hlim ih =>
    rw [stageRec_limit hlim]
    dsimp only [stageLim]
    let _ : Small.{0} (Set.Iio α) := small_Iio_of_lt_ord hα
    let I := Shrink.{0} (Set.Iio α)
    let e := equivShrink (Set.Iio α)
    have helem : ZFSet.IsElementarySubmodel
        (ZFSet.sUnion (ZFSet.range fun i : Set.Iio α ↦ (stageRec i.1).M))
        (ZFSet.hereditarilyLt thetaCard) :=
      isElementarySubmodel_sUnion_Iio hlim (fun β hβα ↦ (ih β hβα (hβα.trans hα)).1.1)
        (fun β₁ β₂ h12 h2α ↦ ((ih β₂ h2α (h2α.trans hα)).2.1 β₁ h12).1)
    have hmemM : ∀ z : ZFSet.{0},
        z ∈ ZFSet.sUnion (ZFSet.range fun i : Set.Iio α ↦ (stageRec i.1).M) ↔
          ∃ β < α, z ∈ (stageRec β).M := by
      intro z; simp only [ZFSet.mem_sUnion, ZFSet.mem_range, Subtype.exists, Set.mem_Iio,
        exists_prop, exists_exists_and_eq_and]
    have hα_card : α.card < Cardinal.boundingNumber := Cardinal.lt_ord.mp hα
    have hM_card : (ZFSet.sUnion (ZFSet.range fun i : Set.Iio α ↦ (stageRec i.1).M)).card <
        Cardinal.boundingNumber := by
      let U := ZFSet.sUnion (ZFSet.range fun i : Set.Iio α ↦ (stageRec i.1).M)
      let ν : Cardinal.{0} := max Cardinal.aleph0 (⨆ i : Set.Iio α, (stageRec i.1).M.card)
      have hν_lt : ν < Cardinal.boundingNumber := max_lt Cardinal.aleph0_lt_boundingNumber
        (iSup_card_Iio_lt_boundingNumber hα _ fun i ↦ (ih i.1 i.2 (i.2.trans hα)).1.2.1)
      choose idx hidx_lt hidx_mem using fun z : U ↦ (hmemM z.1).mp z.2
      have hle : U.card ≤ α.card * ν := by
        rw [← Cardinal.lift_le.{1, 0}, ← ZFSet.cardinalMk_coe_sort]
        let fInj : U → Σ s : I, ↥((stageRec (e.symm s).1).M) := fun z ↦
          ⟨e ⟨idx z, hidx_lt z⟩, ⟨z.1, by simpa using hidx_mem z⟩⟩
        have hinj : Function.Injective fInj := fun _ _ h ↦
          Subtype.ext (congr_arg (fun p : Σ s : I, ↥((stageRec (e.symm s).1).M) ↦ p.2.1) h)
        calc #U ≤ #(Σ s : I, ↥((stageRec (e.symm s).1).M)) := Cardinal.mk_le_of_injective hinj
          _ = Cardinal.sum fun s : I ↦ #↥((stageRec (e.symm s).1).M) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum fun _ : I ↦ Cardinal.lift.{1, 0} ν := by
              refine Cardinal.sum_le_sum _ _ fun s ↦ ?_
              rw [ZFSet.cardinalMk_coe_sort]
              have hbnd : BddAbove (Set.range fun j : Set.Iio α ↦ (stageRec j.1).M.card) :=
                ⟨Cardinal.boundingNumber, Set.forall_mem_range.mpr fun j ↦
                  (ih j.1 j.2 (j.2.trans hα)).1.2.1.le⟩
              exact Cardinal.lift_le.mpr ((le_ciSup hbnd (e.symm s)).trans (le_max_right _ _))
          _ = Cardinal.lift.{1, 0} (α.card * ν) := by
              rw [Cardinal.sum_const, card_shrink_eq_of_mk_eq (Ordinal.cardinalMk_Iio α),
                Cardinal.lift_mul, Cardinal.lift_id']
      exact hle.trans_lt (Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_boundingNumber.le hα_card hν_lt)
    have hne_iio : Nonempty (Set.Iio α) := ⟨⟨0, hlim.pos⟩⟩
    have hτ_basis : IsClopenBasis (⋃ i : Set.Iio α, (stageRec i.1).τ) :=
      IsClopenBasis.iUnion_chain (fun i : Set.Iio α ↦ (ih i.1 i.2 (i.2.trans hα)).1.2.2.1)
        fun i j ↦ ⟨⟨max i.1 j.1, Set.mem_Iio.mpr (max_lt i.2 j.2)⟩,
          ((ih _ (max_lt i.2 j.2) ((max_lt i.2 j.2).trans hα)).2.1 i.1 (le_max_left _ _)).2,
          ((ih _ (max_lt i.2 j.2) ((max_lt i.2 j.2).trans hα)).2.1 j.1 (le_max_right _ _)).2⟩
    have htau0_sub : tau0 ⊆ ⋃ i : Set.Iio α, (stageRec i.1).τ :=
      (ih 0 hlim.pos (hlim.pos.trans hα)).1.2.2.2.1.trans
        (Set.subset_iUnion (fun i : Set.Iio α ↦ (stageRec i.1).τ) ⟨0, hlim.pos⟩)
    have hτ_card : #(⋃ i : Set.Iio α, (stageRec i.1).τ) < Cardinal.boundingNumber := by
      let ν : Cardinal.{0} := max Cardinal.aleph0 (⨆ i : Set.Iio α, #(stageRec i.1).τ)
      have hν_lt : ν < Cardinal.boundingNumber := max_lt Cardinal.aleph0_lt_boundingNumber
        (iSup_card_Iio_lt_boundingNumber hα _ fun i ↦ (ih i.1 i.2 (i.2.trans hα)).1.2.2.2.2)
      have h2 : (⋃ i : Set.Iio α, (stageRec i.1).τ) = ⋃ s : I, (stageRec (e.symm s).1).τ := by
        ext x; simp only [Set.mem_iUnion]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩, fun ⟨s, hs⟩ ↦ ⟨e.symm s, hs⟩⟩
      rw [h2]
      calc #(⋃ s : I, (stageRec (e.symm s).1).τ)
          ≤ #I * ⨆ s : I, #(stageRec (e.symm s).1).τ := Cardinal.mk_iUnion_le _
        _ ≤ #I * ν := by
            gcongr; refine ciSup_le' fun s ↦ ?_
            exact (le_ciSup ⟨Cardinal.boundingNumber, fun _ ⟨j, hj⟩ ↦
              hj ▸ (ih j.1 j.2 (j.2.trans hα)).1.2.2.2.2.le⟩ (e.symm s)).trans (le_max_right _ _)
        _ = α.card * ν := by rw [card_shrink_eq_of_mk_eq (Ordinal.cardinalMk_Iio α)]
        _ < Cardinal.boundingNumber :=
            Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_boundingNumber.le hα_card hν_lt
    have hord_lim : ∃ δ < Cardinal.boundingNumber.ord,
        ∀ ξ < Cardinal.boundingNumber.ord,
          ξ.toZFSet ∈ ZFSet.sUnion (ZFSet.range fun i : Set.Iio α ↦ (stageRec i.1).M) ↔
            ξ < δ := by
      choose δ_i hδ_lt_i hδ_iff_i using fun i : Set.Iio α ↦ (ih i.1 i.2 (i.2.trans hα)).2.2
      have hb : BddAbove (Set.range δ_i) :=
        ⟨Cardinal.boundingNumber.ord, fun _ ⟨j, hj⟩ ↦ hj ▸ (hδ_lt_i j).le⟩
      refine ⟨⨆ i : Set.Iio α, δ_i i, iSup_ord_Iio_lt_boundingNumber hα δ_i hδ_lt_i,
        fun ξ hξ ↦ ?_⟩
      rw [hmemM]
      exact ⟨fun ⟨β, hβα, hξM⟩ ↦ ((hδ_iff_i ⟨β, hβα⟩ ξ hξ).mp hξM).trans_le (le_ciSup hb ⟨β, hβα⟩),
        fun hξδ ↦ let ⟨i, hξi⟩ := (lt_ciSup_iff hb).mp hξδ; ⟨i.1, i.2, (hδ_iff_i i ξ hξ).mpr hξi⟩⟩
    refine ⟨⟨helem, hM_card, hτ_basis, htau0_sub, hτ_card⟩, fun γ hγ ↦ ?_, hord_lim⟩
    rcases eq_or_lt_of_le hγ with rfl | hγα
    · rw [stageRec_limit hlim]; exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    · exact ⟨fun z hz ↦ (hmemM z).mpr ⟨γ, hγα, hz⟩,
        Set.subset_iUnion (fun i : Set.Iio α ↦ (stageRec i.1).τ) ⟨γ, hγα⟩⟩

private lemma stageSucc_spec (β : BIdx) :
    StageSuccSpec β.1 β.2 (stageRec β.1) (stageRec (β.1 + 1)) := by
  obtain ⟨hpre_β, _, hord_β⟩ := stageRec_inv β.1 β.2
  have hex : ∃ (hβ' : β.1 < Cardinal.boundingNumber.ord), StagePrecond (stageRec β.1) ∧
      (∃ δ < Cardinal.boundingNumber.ord,
        ∀ γ < Cardinal.boundingNumber.ord, γ.toZFSet ∈ (stageRec β.1).M ↔ γ < δ) :=
    ⟨β.2, hpre_β, hord_β⟩
  rw [stageRec_add_one]
  dsimp only [stageSucc]; simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec (stageSucc_aux β.1 (stageRec β.1) β.2 hpre_β hord_β)

/-- Successor stage index $\beta + 1 < \mathfrak{b}$. -/
@[expose]
def succBIdx (β : BIdx) : BIdx :=
  ⟨β.1 + 1, (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_boundingNumber.le).add_one_lt β.2⟩

theorem M_stage_sub {γ α : BIdx} (h : γ.1 ≤ α.1) : M_stage γ ⊆ M_stage α :=
  ((stageRec_inv α.1 α.2).2.1 γ.1 h).1

theorem tau_stage_sub {γ α : BIdx} (h : γ.1 ≤ α.1) : tau_stage γ ⊆ tau_stage α :=
  ((stageRec_inv α.1 α.2).2.1 γ.1 h).2

theorem mem_tau_stage_limit {μ : BIdx} (hμ : Order.IsSuccLimit μ.1) {U : Set ℚ} :
    U ∈ tau_stage μ ↔ ∃ β : Set.Iio μ.1, U ∈ tau_stage ⟨β.1, β.2.trans μ.2⟩ := by
  change U ∈ (stageRec μ.1).τ ↔ _
  rw [stageRec_limit hμ]
  dsimp [stageLim, tau_stage]
  simp only [Set.mem_iUnion, Subtype.exists, Set.mem_Iio, exists_prop]

theorem isClopenBasis_tau_stage (α : BIdx) : IsClopenBasis (tau_stage α) :=
  (stageRec_inv α.1 α.2).1.2.2.1

theorem tau0_sub_tau_stage (α : BIdx) : tau0 ⊆ tau_stage α :=
  (stageRec_inv α.1 α.2).1.2.2.2.1

theorem card_tau_stage_lt (α : BIdx) : #(tau_stage α) < Cardinal.boundingNumber :=
  (stageRec_inv α.1 α.2).1.2.2.2.2

theorem fHat_stage_strictMono (β : BIdx) : StrictMono (fHat_stage β) :=
  (stageSucc_spec β).fHat_mono

theorem fHat_stage_eventually_le {β μ : BIdx} (hβμ : β.1 < μ.1) :
    fHat_stage β ≤ᶠ[atTop] fHat_stage μ := by
  have hmem : seqToZF (fHat_stage β) ∈ M_stage (succBIdx β) := (stageSucc_spec β).fHat_mem
  exact (stageSucc_spec μ).fHat_dom _ (M_stage_sub (Order.add_one_le_iff.mpr hβμ) hmem)

theorem unboundedFam_eventually_le_fHat_stage {ξ μ : BIdx} (hξμ : ξ.1 < μ.1) :
    unboundedFam ξ ≤ᶠ[atTop] fHat_stage μ := by
  have hmem : seqToZF (unboundedFam ξ) ∈ M_stage (succBIdx ξ) := (stageSucc_spec ξ).unb_mem
  exact (stageSucc_spec μ).fHat_dom _ (M_stage_sub (Order.add_one_le_iff.mpr hξμ) hmem)

theorem rho_stage_ne {ξ₁ ξ₂ : BIdx} (hne : ξ₁ ≠ ξ₂) : rho_stage ξ₁ ≠ rho_stage ξ₂ := by
  have hord : ξ₁.1 ≠ ξ₂.1 := fun h ↦ hne (Subtype.ext h)
  rcases lt_or_gt_of_ne hord with h12 | h21
  · intro heq
    have hmem0 : branchToZF (rho_stage ξ₁) ∈ M_stage (succBIdx ξ₁) := (stageSucc_spec ξ₁).rho_mem
    have hmem : branchToZF (rho_stage ξ₁) ∈ M_stage ξ₂ :=
      M_stage_sub (Order.add_one_le_iff.mpr h12) hmem0
    rw [heq] at hmem; exact (stageSucc_spec ξ₂).rho_notMem hmem
  · intro heq
    have hmem0 : branchToZF (rho_stage ξ₂) ∈ M_stage (succBIdx ξ₂) := (stageSucc_spec ξ₂).rho_mem
    have hmem : branchToZF (rho_stage ξ₂) ∈ M_stage ξ₁ :=
      M_stage_sub (Order.add_one_le_iff.mpr h21) hmem0
    rw [← heq] at hmem; exact (stageSucc_spec ξ₁).rho_notMem hmem

theorem ringRule_inductive (γ : BIdx) :
    ∀ {μ : BIdx}, μ.1 < γ.1 → ∀ {q : ℚ} {W : Set ℚ}, W ∈ tau_stage γ → q ∈ W →
      ∃ U ∈ tau_stage μ, q ∈ U ∧
        ∃ F : Finset BIdx, (∀ ξ ∈ F, μ.1 ≤ ξ.1 ∧ ξ.1 < γ.1) ∧
          (U ∩ I_set q (fHat_stage μ)) \ W ⊆ ⋃ ξ ∈ F, badBranch_stage ξ := by
  obtain ⟨γ₀, hγ₀⟩ := γ
  induction γ₀ using Ordinal.limitRecOn with
  | zero => intro μ hμ; exact (not_lt_of_ge (zero_le (a := μ.1)) hμ).elim
  | add_one β ih =>
    have hβ : β < Cardinal.boundingNumber.ord := (Order.lt_add_one_iff.mpr le_rfl).trans hγ₀
    let βIdx : BIdx := ⟨β, hβ⟩
    intro μ hμ q W hW hqW
    have hμβ : μ.1 ≤ β := Order.lt_add_one_iff.mp hμ
    obtain ⟨U₁, hU₁, hqU₁, hring₁⟩ := (stageSucc_spec βIdx).ring q W hW hqW
    rcases eq_or_lt_of_le hμβ with h_eq | hlt
    · obtain rfl : μ = βIdx := Subtype.ext h_eq
      refine ⟨U₁, hU₁, hqU₁, {βIdx}, ?_, ?_⟩
      · intro ξ hξ; rw [Finset.mem_singleton] at hξ; subst hξ
        exact ⟨le_rfl, Order.lt_add_one_iff.mpr le_rfl⟩
      · intro x hx
        exact Set.mem_iUnion₂.mpr ⟨βIdx, Finset.mem_singleton_self _, hring₁ hx⟩
    · obtain ⟨U₀, hU₀, hqU₀, F₀, hF₀_bounds, hring₀⟩ := ih hβ hlt hU₁ hqU₁
      have hE_fin : (I_set q (fHat_stage μ) \ I_set q (fHat_stage βIdx)).Finite :=
        almostSubset_iff.mp (I_set_almostSubset_of_eventually_le (fHat_stage_eventually_le hlt))
      obtain ⟨U, hU, hqU, hUU₀, hdisj⟩ := shrink_nbhd_avoiding_finite (isClopenBasis_tau_stage μ)
        (tau0_sub_tau_stage μ) hU₀ hqU₀ hE_fin fun hmem ↦ not_mem_I_set_self q _ hmem.1
      refine ⟨U, hU, hqU, insert βIdx F₀, ?_, ?_⟩
      · intro ξ hξ
        rcases Finset.mem_insert.mp hξ with rfl | hξ₀
        · exact ⟨hlt.le, Order.lt_add_one_iff.mpr le_rfl⟩
        · exact ⟨(hF₀_bounds ξ hξ₀).1,
            (hF₀_bounds ξ hξ₀).2.trans (Order.lt_add_one_iff.mpr le_rfl)⟩
      · intro x ⟨⟨hxU, hxIμ⟩, hxW⟩
        have hxIβ : x ∈ I_set q (fHat_stage βIdx) := by
          by_contra hxnot; exact Set.disjoint_left.mp hdisj hxU ⟨hxIμ, hxnot⟩
        by_cases hxU₁ : x ∈ U₁
        · exact Set.mem_iUnion₂.mpr
            ⟨βIdx, Finset.mem_insert_self _ _, hring₁ ⟨⟨hxU₁, hxIβ⟩, hxW⟩⟩
        · obtain ⟨ξ, hξ₀, hxB⟩ := Set.mem_iUnion₂.mp (hring₀ ⟨⟨hUU₀ hxU, hxIμ⟩, hxU₁⟩)
          exact Set.mem_iUnion₂.mpr ⟨ξ, Finset.mem_insert_of_mem hξ₀, hxB⟩
  | limit α hlim ih =>
    intro μ hμ q W hW hqW
    have hW' : W ∈ ⋃ i : Set.Iio α, (stageRec i.1).τ := by
      change W ∈ (stageRec α).τ at hW; rw [stageRec_limit hlim] at hW; exact hW
    obtain ⟨⟨β, hβα⟩, hWβ⟩ := Set.mem_iUnion.mp hW'
    have hμ1_lt : μ.1 + 1 < α := hlim.add_one_lt hμ
    let βIdx : BIdx := ⟨β, hβα.trans hγ₀⟩
    let γ' : BIdx := ⟨max (μ.1 + 1) β, (max_lt hμ1_lt hβα).trans hγ₀⟩
    have hWβ' : W ∈ tau_stage βIdx := hWβ
    have hμγ' : μ.1 < γ'.1 := (Order.lt_add_one_iff.mpr le_rfl).trans_le (le_max_left _ _)
    obtain ⟨U, hU, hqU, F, hF_bounds, hring⟩ :=
      ih γ'.1 (max_lt hμ1_lt hβα) γ'.2 hμγ' (tau_stage_sub (le_max_right _ _) hWβ') hqW
    exact ⟨U, hU, hqU, F, fun ξ hξ ↦
      ⟨(hF_bounds ξ hξ).1, (hF_bounds ξ hξ).2.trans (max_lt hμ1_lt hβα)⟩, hring⟩

theorem finite_Q_part_inter_badBranch_stage (t : List Bool) (β : BIdx) :
    (Q_part t ∩ badBranch_stage β).Finite := by
  let N : ℕ := unboundedFam β t.length
  have hsub : Q_part t ∩ badBranch_stage β ⊆ enumRat '' (Finset.range N : Set ℕ) := by
    intro q ⟨hqQ, hqB⟩
    obtain ⟨n, hqQ', hq_lt⟩ := mem_badBranchSet_iff.mp hqB
    have hteq : t = List.ofFn (fun i : Fin n ↦ rho_stage β i) :=
      (mem_Q_part_iff_phiMap_eq.mp hqQ).symm.trans (mem_Q_part_iff_phiMap_eq.mp hqQ')
    have hlen : t.length = n := by have := congr_arg List.length hteq; simpa using this
    subst hlen
    exact ⟨enumRat.symm q, Finset.mem_coe.mpr (Finset.mem_range.mpr hq_lt),
      enumRat.apply_symm_apply q⟩
  exact ((Finset.finite_toSet (Finset.range N)).image enumRat).subset hsub

private def zeroBIdx : BIdx :=
  ⟨0, (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_boundingNumber.le).pos⟩

private lemma finite_seqQPart_sdiff_I_set (q : ℚ) (t : List Bool) (μ : BIdx) :
    (seqQPart q t \ I_set q (fHat_stage μ)).Finite := by
  have hbnd_mem : boundSeqQPart q t ∈ modelSeqs (M_stage μ) := by
    have hmem : seqToZF (boundSeqQPart q t) ∈ M_stage zeroBIdx := by
      change seqToZF (boundSeqQPart q t) ∈ (stageRec 0).M
      rw [stageRec_zero]
      exact stageZero_props.2.1 q t
    exact M_stage_sub (zero_le (a := μ.1)) hmem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((stageSucc_spec μ).fHat_dom _ hbnd_mem)
  have hx_tau0 := (seqQPart_spec q t).2
  have hfin_u0 : (seqQPart q t \ basicNbhd q 0).Finite :=
    (seqConvergesIn_iff.mp hx_tau0).2 (basicNbhd q 0) (basicNbhd_mem_tau0 q 0)
      (mem_basicNbhd_self q 0)
  have hfin_ann : ∀ n : ℕ, (seqQPart q t ∩ annulus q n).Finite := fun n ↦
    ((seqConvergesIn_iff.mp hx_tau0).2 (basicNbhd q (n + 1))
      (basicNbhd_mem_tau0 q (n + 1)) (mem_basicNbhd_self q (n + 1))).subset
      fun _ ⟨hyI, hy_ann⟩ ↦ ⟨hyI, (mem_annulus_iff.mp hy_ann).2⟩
  have hsub : seqQPart q t \ I_set q (fHat_stage μ) ⊆
      ({q} ∪ (seqQPart q t \ basicNbhd q 0)) ∪
        ⋃ n ∈ Finset.range N, (seqQPart q t ∩ annulus q n) := by
    intro x ⟨hxI, hx_not⟩
    by_cases hxq : x = q
    · exact Or.inl (Or.inl hxq)
    · by_cases hx0 : x ∈ basicNbhd q 0
      · refine Or.inr ?_
        have hex_n : ∃ n : ℕ, x ∈ annulus q n := by
          by_contra! hall
          have hall_in : ∀ n : ℕ, x ∈ basicNbhd q n := fun n ↦ Nat.rec hx0
            (fun k ih ↦ by by_contra hk1; exact hall k (mem_annulus_iff.mpr ⟨ih, hk1⟩)) n
          exact hxq (Set.mem_singleton_iff.mp (iInter_basicNbhd q ▸ Set.mem_iInter.mpr hall_in))
        obtain ⟨n, hx_ann⟩ := hex_n
        refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), hxI, hx_ann⟩
        by_contra! hnN
        apply hx_not; rw [mem_I_set_iff]
        refine ⟨n, mem_I_slice_iff.mpr
          ⟨⟨enumRat.symm x, ?_, enumRat.apply_symm_apply x⟩, hx_ann⟩⟩
        have hlt_bnd : enumRat.symm x < boundSeqQPart q t n := by
          change enumRat.symm x < (((hfin_ann n).toFinset.image enumRat.symm).sup id) + 1
          exact Nat.lt_succ_of_le (Finset.le_sup (f := id)
            (Finset.mem_image.mpr ⟨x, (hfin_ann n).mem_toFinset.mpr ⟨hxI, hx_ann⟩, rfl⟩))
        exact hlt_bnd.trans_le (hN n hnN)
      · exact Or.inl (Or.inr ⟨hxI, hx0⟩)
  exact (((Set.finite_singleton q).union hfin_u0).union
    ((Finset.finite_toSet (Finset.range N)).biUnion fun n _ ↦ hfin_ann n)).subset hsub

/-- Final limit clopen basis $\tau_{\mathfrak{b}} = \bigcup_{\alpha < \mathfrak{b}} \tau_\alpha$
on $\mathbb{Q}$. -/
noncomputable def tau_b : Set (Set ℚ) := ⋃ α : BIdx, tau_stage α

theorem mem_tau_b_iff {W : Set ℚ} : W ∈ tau_b ↔ ∃ α : BIdx, W ∈ tau_stage α :=
  Set.mem_iUnion

theorem isClopenBasis_tau_b : IsClopenBasis tau_b :=
  let _ : Nonempty BIdx := ⟨zeroBIdx⟩
  IsClopenBasis.iUnion_chain isClopenBasis_tau_stage fun i j ↦
    ⟨⟨max i.1 j.1, max_lt i.2 j.2⟩,
      tau_stage_sub (le_max_left _ _), tau_stage_sub (le_max_right _ _)⟩

theorem tau0_sub_tau_b : tau0 ⊆ tau_b :=
  (tau0_sub_tau_stage zeroBIdx).trans (Set.subset_iUnion tau_stage zeroBIdx)

theorem card_tau_b_le : #tau_b ≤ Cardinal.boundingNumber := by
  let I := Shrink.{0} BIdx
  let e := equivShrink BIdx
  have heq : tau_b = ⋃ s : I, tau_stage (e.symm s) := by
    ext x; simp only [tau_b, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩, fun ⟨s, hs⟩ ↦ ⟨e.symm s, hs⟩⟩
  rw [heq]
  calc #(⋃ s : I, tau_stage (e.symm s))
      ≤ #I * ⨆ s : I, #(tau_stage (e.symm s)) := Cardinal.mk_iUnion_le _
    _ ≤ #I * Cardinal.boundingNumber := by
        gcongr; exact ciSup_le' fun s ↦ (card_tau_stage_lt (e.symm s)).le
    _ = Cardinal.boundingNumber * Cardinal.boundingNumber := by
        rw [card_shrink_eq_of_mk_eq mk_BIdx]
    _ = Cardinal.boundingNumber := Cardinal.mul_eq_self Cardinal.aleph0_lt_boundingNumber.le

theorem dense_Q_part_tau_b (t : List Bool) :
    @Dense ℚ (basisTopology tau_b) (Q_part t) := by
  let _ : TopologicalSpace ℚ := basisTopology tau_b
  rw [isClopenBasis_tau_b.isTopologicalBasis.dense_iff]
  intro W hW ⟨q, hqW⟩
  obtain ⟨γ, hWγ⟩ := mem_tau_b_iff.mp hW
  let γ1 := succBIdx γ
  have hWγ1 : W ∈ tau_stage γ1 := tau_stage_sub (Order.lt_add_one_iff.mpr le_rfl).le hWγ
  have h0γ1 : zeroBIdx.1 < γ1.1 := Order.lt_add_one_iff.mpr (zero_le (a := γ.1))
  obtain ⟨U, hU, hqU, F, _, hring⟩ := ringRule_inductive γ1 h0γ1 hWγ1 hqW
  have hτ0 : tau_stage zeroBIdx = tau0 := by
    dsimp [tau_stage, zeroBIdx]; rw [stageRec_zero]; exact stageZero_props.2.2.2.2
  have hinf := (seqConvergesIn_iff.mp (seqQPart_spec q t).2).1
  have hfinU : (seqQPart q t \ U).Finite :=
    (seqConvergesIn_iff.mp (seqQPart_spec q t).2).2 U (hτ0 ▸ hU) hqU
  have hfinI := finite_seqQPart_sdiff_I_set q t zeroBIdx
  have hfinB : (seqQPart q t ∩ ⋃ ξ ∈ F, badBranch_stage ξ).Finite := by
    rw [Set.inter_iUnion₂]
    exact (Finset.finite_toSet F).biUnion fun ξ _ ↦
      (finite_Q_part_inter_badBranch_stage t ξ).subset fun _ hx ↦
        ⟨(seqQPart_spec q t).1 hx.1, hx.2⟩
  have hsub : seqQPart q t ⊆ (seqQPart q t \ U) ∪ (seqQPart q t \ I_set q (fHat_stage zeroBIdx)) ∪
      (seqQPart q t ∩ ⋃ ξ ∈ F, badBranch_stage ξ) ∪ (seqQPart q t ∩ W) := by
    intro x hx
    by_cases hxU : x ∈ U
    · by_cases hxI : x ∈ I_set q (fHat_stage zeroBIdx)
      · by_cases hxW : x ∈ W
        · exact Or.inr ⟨hx, hxW⟩
        · exact Or.inl (Or.inr ⟨hx, hring ⟨⟨hxU, hxI⟩, hxW⟩⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hx, hxI⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hx, hxU⟩))
  have hne : (seqQPart q t ∩ W).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.union_empty] at hsub
    exact hinf ((hfinU.union hfinI).union hfinB |>.subset hsub)
  obtain ⟨x, hxI, hxW⟩ := hne
  exact ⟨x, hxW, (seqQPart_spec q t).1 hxI⟩

theorem isClosed_badBranch_tau_b (α : BIdx) :
    @IsClosed ℚ (basisTopology tau_b) (badBranchSet α (rho_stage α)) := by
  let _ : TopologicalSpace ℚ := basisTopology tau_b
  rw [← isOpen_compl_iff]
  have hop : @IsOpen ℚ (basisTopology (tau_stage (succBIdx α)))
      (badBranchSet α (rho_stage α))ᶜ :=
    (@isOpen_compl_iff ℚ _ (basisTopology (tau_stage (succBIdx α)))).mpr
      ((stageSucc_spec α).B_sub_closed _ Set.Subset.rfl)
  exact TopologicalSpace.generateFrom_anti (Set.subset_iUnion tau_stage (succBIdx α)) _ hop

theorem not_isHSeparableSpace_tau_b :
    ¬ @Topology.IsHSeparableSpace ℚ (basisTopology tau_b) :=
  not_isHSeparableSpace_of_dense_Q_part isClopenBasis_tau_b dense_Q_part_tau_b
    fun α ↦ ⟨rho_stage α, isClosed_badBranch_tau_b α⟩

theorem piWeight_tau_b_eq :
    @TopologicalSpace.piWeight ℚ (basisTopology tau_b) = Cardinal.boundingNumber := by
  refine le_antisymm ?_ ?_
  · exact ((@TopologicalSpace.piWeight_le_topologicalWeight ℚ (basisTopology tau_b)).trans
      (@TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis
        ℚ (basisTopology tau_b) tau_b isClopenBasis_tau_b.isTopologicalBasis)).trans
      card_tau_b_le
  · by_contra! hlt
    exact not_isHSeparableSpace_tau_b
      (@Topology.IsHSeparableSpace.of_countable_piWeight_lt_boundingNumber
        ℚ (basisTopology tau_b) inferInstance (by simpa using hlt))

/-- Finite prefix $\rho \upharpoonright n$ of a binary branch $\rho \in 2^\omega$. -/
@[expose]
def branchPrefix (ρ : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n ↦ ρ i)

@[simp]
theorem branchPrefix_length (ρ : ℕ → Bool) (n : ℕ) : (branchPrefix ρ n).length = n := by
  simp [branchPrefix]

@[simp]
theorem branchPrefix_getElem (ρ : ℕ → Bool) (n i : ℕ) (hi : i < (branchPrefix ρ n).length) :
    (branchPrefix ρ n)[i]'hi = ρ i := by
  simp [branchPrefix]

theorem branchPrefix_isPrefix_of_le (ρ : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    branchPrefix ρ m <+: branchPrefix ρ n := by
  rw [List.prefix_iff_getElem]
  exact ⟨by simp [hmn], fun i hi ↦ by simp⟩

theorem exists_chain_or_antichain_subseq {I : Set ℚ} (hI : I.Infinite) :
    ∃ (I' : Set ℚ) (ψ : ℕ → Bool), I' ⊆ I ∧ I'.Infinite ∧
      ((∃ t : List Bool, phiMap '' I' = {t}) ∨
       IsPrefixAntiChain (phiMap '' I') ∨
       (phiMap '' I' ⊆ Set.range (branchPrefix ψ) ∧ Set.InjOn phiMap I')) := by
  classical
  by_cases hT : (phiMap '' I).Finite
  · let _ : Finite (phiMap '' I) := hT.to_subtype
    let _ : Infinite I := Set.infinite_coe_iff.mpr hI
    obtain ⟨t, ht_inf⟩ := Finite.exists_infinite_fiber
      (fun x : I ↦ (⟨phiMap x.1, ⟨x.1, x.2, rfl⟩⟩ : phiMap '' I))
    let I' : Set ℚ := {x ∈ I | phiMap x = t.1}
    have hI'_inf : I'.Infinite := by
      have hpre : ((fun x : I ↦ (⟨phiMap x.1, ⟨x.1, x.2, rfl⟩⟩ : phiMap '' I)) ⁻¹' {t}).Infinite :=
        Set.infinite_coe_iff.mp ht_inf
      refine (hpre.image Subtype.val_injective.injOn).mono ?_
      rintro x ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa [Subtype.ext_iff] using hy⟩
    refine ⟨I', fun _ ↦ false, fun _ h ↦ h.1, hI'_inf, Or.inl ⟨t.1, ?_⟩⟩
    ext s; simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx.2,
      fun h ↦ let ⟨x, hx⟩ := hI'_inf.nonempty; ⟨x, hx, by rw [h]; exact hx.2⟩⟩
  · obtain ⟨T', hT'_sub, hT'_inf, hch_or_ach⟩ := exists_infinite_chain_or_antichain hT
    have := Set.infinite_coe_iff.mpr hT'_inf
    choose xOf hxOf_mem hxOf_phi using fun s : T' ↦ hT'_sub s.2
    let I' : Set ℚ := Set.range xOf
    have hxOf_inj : Function.Injective xOf := fun a b h ↦
      Subtype.ext ((hxOf_phi a).symm.trans ((congr_arg phiMap h).trans (hxOf_phi b)))
    have hphi_eq : phiMap '' I' = T' := by
      ext s; simp only [I', Set.mem_image, Set.mem_range, exists_exists_eq_and]
      exact ⟨fun ⟨a, ha⟩ ↦ by rw [hxOf_phi a] at ha; exact ha ▸ a.2,
        fun hs ↦ ⟨⟨s, hs⟩, hxOf_phi ⟨s, hs⟩⟩⟩
    have hinj : Set.InjOn phiMap I' := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h; rw [hxOf_phi a, hxOf_phi b] at h; rw [Subtype.ext h]
    rcases hch_or_ach with hch | hach
    · have hex_long : ∀ n : ℕ, ∃ t ∈ T', n < t.length := by
        intro n
        have hfin_le : {t ∈ T' | t.length ≤ n}.Finite := by
          let enc : {t ∈ T' | t.length ≤ n} → Fin (n + 1) × (Fin (n + 1) → Bool) := fun t ↦
            (⟨t.1.length, Nat.lt_succ_of_le t.2.2⟩, fun i ↦ t.1.getD i.1 false)
          refine Finite.of_injective enc fun a b h ↦ Subtype.ext ?_
          have hlen : a.1.length = b.1.length := Fin.mk.inj (Prod.mk.inj h).1
          have hfun := (Prod.mk.inj h).2
          refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
          have h1 := congr_fun hfun ⟨i, Nat.lt_succ_of_lt (hi1.trans_le a.2.2)⟩
          simpa [enc, hi1, hi2] using h1
        obtain ⟨t, htT, hnot⟩ := (hT'_inf.sdiff hfin_le).nonempty
        exact ⟨t, htT, Nat.not_le.mp fun hle ↦ hnot ⟨htT, hle⟩⟩
      choose tLong htLong_mem htLong_len using hex_long
      let ψ : ℕ → Bool := fun n ↦ (tLong n)[n]'(htLong_len n)
      refine ⟨I', ψ, by rintro _ ⟨s, rfl⟩; exact hxOf_mem s,
        Set.infinite_range_of_injective hxOf_inj, Or.inr (Or.inr ⟨?_, hinj⟩)⟩
      rw [hphi_eq]; intro s hsT
      refine ⟨s.length, List.ext_getElem (by simp [branchPrefix]) fun i hi1 hi2 ↦ ?_⟩
      simp only [branchPrefix, List.getElem_ofFn, ψ]
      have hi_s : i < s.length := by simpa using hi1
      rcases (isPrefixChain_iff.mp hch) s hsT (tLong i) (htLong_mem i) with hp1 | hp2
      · exact (List.IsPrefix.getElem hp1 hi_s).symm
      · exact List.IsPrefix.getElem hp2 (htLong_len i)
    · exact ⟨I', fun _ ↦ false, by rintro _ ⟨s, rfl⟩; exact hxOf_mem s,
        Set.infinite_range_of_injective hxOf_inj, Or.inr (Or.inl (hphi_eq ▸ hach))⟩

end

end Papers.arxiv_2509_22590
