module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.MetabelianForward
public import Papers.arxiv_2505_04816.MetabelianReverse
public import Papers.arxiv_2505_04816.PropositionProofs

import TauCeti.Topology.Algebra.Group.Profinite.Free.ULift
import TauCeti.Topology.Algebra.Group.Profinite.Hopfian
import Mathlib.GroupTheory.Sylow

/-!
# Finite Axiomatizability of $F/D_2$ and $F/Q$ Among Profinite Groups

This module proves finite axiomatizability among all profinite groups for the free 2-generator
metabelian pro-$p$ group `FreeMetabelianProP p` ($F/D_2$, Theorem `\ref{meta}`, `[M]` Th. 1)
and the free 2-generator centre-by-metabelian pro-$p$ group `FreeCentreByMetabelianProP p`
($F/Q$, the first half of Theorem `\ref{mainthm}` in `arXiv:2505.04816`).

## Main declarations

* `Papers.arxiv_2505_04816.realize_sentence_of_mulEquiv`: transport of `Sentence.Realize`
  across group isomorphisms between arbitrary universes.
* `Papers.arxiv_2505_04816.center_freeMetabelianProP_eq_bot`: $\mathrm{Z}(F/D_2) = 1$.
* `Papers.arxiv_2505_04816.isFinitelyAxiomatizableAmongProfinite_freeMetabelianProP`:
  Theorem `\ref{meta}` (`[M]`, Th. 1).
* `Papers.arxiv_2505_04816.isProP_freeCentreByMetabelianProP`,
  `Papers.arxiv_2505_04816.center_freeCentreByMetabelianProP_eq`: pro-$p$ property and center
  $\mathrm{Z}(F/Q) = D_2/Q$.
* `Papers.arxiv_2505_04816.centreByMetabelianProPSentence`,
  `Papers.arxiv_2505_04816.centreByMetabelianFASentence`: first-order sentences $\sigma$ and
  $\tau \wedge \sigma \wedge \gamma$ characterizing $F/Q$.
* `Papers.arxiv_2505_04816.realize_centreByMetabelianFASentence_freeCentreByMetabelianProP`,
  `Papers.arxiv_2505_04816.nonempty_continuousMulEquiv_freeCentreByMetabelianProP_of_realize`,
  `Papers.arxiv_2505_04816.isFinitelyAxiomatizableAmongProfinite_freeCentreByMetabelianProP`:
  first claim of Theorem `\ref{mainthm}`.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Theorem `\ref{mainthm}` lines
  41–45 and Section 2 lines 170–265).

## Formalization Notes

None.
-/

public section

open FirstOrder FirstOrder.Language TauCeti Multiplicative Additive
open scoped MvPowerSeries.WithPiTopology commutatorElement

namespace Papers.arxiv_2505_04816

/-! ### 1. Sentence Transport and Finite Axiomatizability of $F/D_2$ -/

section MetabelianCenterAndFA

/-- First-order sentences in `FirstOrder.Language.group` are invariant under group isomorphisms
across arbitrary universes. -/
theorem realize_sentence_of_mulEquiv.{u, v} {G : Type u} {H : Type v} [Group G] [Group H]
    (e : H ≃* G) (φ : Language.group.Sentence) :
    (let _ := TauCeti.Group.structureOfGroup H; H ⊨ φ) ↔
      (let _ := TauCeti.Group.structureOfGroup G; G ⊨ φ) := by
  let _ := TauCeti.Group.structureOfGroup H
  let _ := TauCeti.Group.structureOfGroup G
  let eL : H ≃[Language.group] G :=
    { toEquiv := e.toEquiv
      map_fun' := fun {n} f x ↦ by
        have h := (MonoidHom.groupLanguageHom e.toMonoidHom).map_fun f x
        simp only [Function.comp_def, MonoidHom.groupLanguageHom_apply] at h
        exact h
      map_rel' := fun {_} r _ ↦ nomatch r }
  exact StrongHomClass.realize_sentence eL φ

/-- The free 2-generator metabelian pro-$p$ group `FreeMetabelianProP p` (`F/D₂`) has trivial
center (`main.tex` lines 128–129). -/
theorem center_freeMetabelianProP_eq_bot (p : ℕ) [Fact p.Prime] :
    Subgroup.center (FreeMetabelianProP p) = ⊥ := by
  obtain ⟨_, x, y, ⟨A, _, hAcar, _, huA, _, _, _, _, _⟩, _, hmod1, _, hmod3, _, hmod5, _, _, _⟩ :=
    (realize_metabelianFASentence_iff p).mp (realize_metabelianFASentence_freeMetabelianProP p)
  have hu1 : commElem y x ≠ 1 := by
    have h := hmod1 1 (hAcar ▸ A.one_mem) 1 (hAcar ▸ A.one_mem) 1 (hAcar ▸ A.one_mem)
    simp only [one_pow, commElem_one_left, mul_one] at h
    exact h
  rw [eq_bot_iff]
  intro g hg
  have hcomm_u : g⁻¹ * commElem y x * g = commElem y x := by
    have h := (Subgroup.mem_center_iff.mp hg) (commElem y x)
    calc
      g⁻¹ * commElem y x * g = g⁻¹ * (commElem y x * g) := by simp [mul_assoc]
      _ = g⁻¹ * (g * commElem y x) := by rw [h]
      _ = commElem y x := by group
  have hgA : g ∈ twoGenCommSet Set.univ x y :=
    hmod3 (commElem y x) (hAcar ▸ huA) hu1 g hcomm_u
  have hcomm_x : commElem g x = 1 := by
    have h := (Subgroup.mem_center_iff.mp hg) x
    calc
      commElem g x = g⁻¹ * x⁻¹ * g * x := commElem_def g x
      _ = g⁻¹ * (x⁻¹ * (g * x)) := by simp [mul_assoc]
      _ = g⁻¹ * (x⁻¹ * (x * g)) := by rw [h]
      _ = 1 := by group
  exact Subgroup.mem_bot.mpr (hmod5 g hgA hcomm_x)

scoped instance instTotallyDisconnectedSpace_freeMetabelianProP (p : ℕ) :
    TotallyDisconnectedSpace (FreeMetabelianProP p) :=
  let _ : IsClosed (secondDerivedSubgroup p : Set (freeProPTwo p)) :=
    isClosed_secondDerivedSubgroup p
  TauCeti.QuotientGroup.instTotallyDisconnectedSpace

scoped instance instTotallyDisconnectedSpace_freeCentreByMetabelianProP (p : ℕ) :
    TotallyDisconnectedSpace (FreeCentreByMetabelianProP p) :=
  let _ : IsClosed (centerByMetabelianKernel p : Set (freeProPTwo p)) :=
    isClosed_centerByMetabelianKernel p
  TauCeti.QuotientGroup.instTotallyDisconnectedSpace

/-- **Theorem `\ref{meta}` (`[M]`, Th. 1)**: `FreeMetabelianProP p` (`F/D₂`) is finitely
axiomatizable among all profinite groups. -/
theorem isFinitelyAxiomatizableAmongProfinite_freeMetabelianProP.{v} (p : ℕ) [Fact p.Prime] :
    IsFinitelyAxiomatizableAmongProfinite.{0, v} (FreeMetabelianProP p) := by
  have _ : CompactSpace (FreeMetabelianProP p) := Quotient.compactSpace
  refine ⟨inferInstance, inferInstance, inferInstance, metabelianFASentence p,
    realize_metabelianFASentence_freeMetabelianProP p, ?_⟩
  intro H _ _ _ _ _
  refine ⟨fun hH ↦ nonempty_continuousMulEquiv_freeMetabelianProP_of_realize hH, ?_⟩
  rintro ⟨e⟩
  exact (realize_sentence_of_mulEquiv e.toMulEquiv (metabelianFASentence p)).mpr
    (realize_metabelianFASentence_freeMetabelianProP p)

end MetabelianCenterAndFA

/-! ### 2. Structure and Forward Realization on $F/Q$ -/

section CentreByMetabelianStructure

/-- `FreeCentreByMetabelianProP p` (`F/Q`) is a pro-$p$ group. -/
theorem isProP_freeCentreByMetabelianProP (p : ℕ) :
    IsProP p (FreeCentreByMetabelianProP p) :=
  (isProP_freeProP p (Fin 2)).quotient (centerByMetabelianKernel p)

/-- The center of `FreeCentreByMetabelianProP p` (`F/Q`) is `D₂ / Q` (`main.tex` lines
178–180). -/
theorem center_freeCentreByMetabelianProP_eq (p : ℕ) [Fact p.Prime] :
    Subgroup.center (FreeCentreByMetabelianProP p) =
      (secondDerivedSubgroup p).map (QuotientGroup.mk' (centerByMetabelianKernel p)) := by
  let Q := centerByMetabelianKernel p
  let D₂ := secondDerivedSubgroup p
  let qQ : freeProPTwo p →* FreeCentreByMetabelianProP p := QuotientGroup.mk' Q
  let π : FreeCentreByMetabelianProP p →* FreeMetabelianProP p :=
    QuotientGroup.map Q D₂ (MonoidHom.id _) (centerByMetabelianKernel_le_secondDerivedSubgroup p)
  have hπ_surj : Function.Surjective π :=
    QuotientGroup.map_surjective_of_surjective Q D₂ (MonoidHom.id _)
      (QuotientGroup.mk'_surjective D₂) (centerByMetabelianKernel_le_secondDerivedSubgroup p)
  apply le_antisymm
  · intro z hz
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective Q z
    have hπz : π (qQ f) ∈ Subgroup.center (FreeMetabelianProP p) := by
      rw [Subgroup.mem_center_iff]
      intro w
      obtain ⟨w₀, rfl⟩ := hπ_surj w
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hz) w₀]
    rw [center_freeMetabelianProP_eq_bot p, Subgroup.mem_bot] at hπz
    have hfD₂ : f ∈ D₂ := (QuotientGroup.eq_one_iff f).mp hπz
    exact ⟨f, hfD₂, rfl⟩
  · rintro _ ⟨d, hd, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro w
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective Q w
    change (QuotientGroup.mk f : FreeCentreByMetabelianProP p) * QuotientGroup.mk d =
      QuotientGroup.mk d * QuotientGroup.mk f
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hcomm : (f * d)⁻¹ * (d * f) = commElem d f := by
      rw [commElem_def]
      group
    rw [hcomm, centerByMetabelianKernel_def]
    exact Subgroup.le_topologicalClosure _ (commElem_mem_commutator hd (Subgroup.mem_top f))

private noncomputable def equivCenterQuotientFreeMetabelian (p : ℕ) [Fact p.Prime] :
    (FreeCentreByMetabelianProP p ⧸ Subgroup.center (FreeCentreByMetabelianProP p)) ≃ₜ*
      FreeMetabelianProP p :=
  (Subgroup.quotientContinuousMulEquivOfEq (center_freeCentreByMetabelianProP_eq p)).trans
    (Subgroup.quotientQuotientContinuousMulEquiv (centerByMetabelianKernel p)
      (secondDerivedSubgroup p) (centerByMetabelianKernel_le_secondDerivedSubgroup p))

private lemma topologicalClosure_pair_eq_top_of_surjective {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {x y : G} (hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤)
    (f : G →* H) (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    (Subgroup.closure ({f x, f y} : Set H)).topologicalClosure = ⊤ := by
  have himg : f '' ({x, y} : Set G) = {f x, f y} := by simp [Set.image_insert_eq]
  rw [← himg]
  exact topologicalClosure_closure_image_eq_top hgen hf_cont hf_surj.denseRange

private lemma card_quotient_proPFrattini_eq_sq {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {x y : G}
    (hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤)
    (ψ : G →* Multiplicative (Fin 2 → ZMod p)) (hψ_cont : Continuous ψ)
    (hψ_surj : Function.Surjective ψ) :
    Nat.card (G ⧸ TauCeti.proPFrattini p G) = p ^ 2 := by
  have hp : Nat.Prime p := Fact.out
  let Φ := TauCeti.proPFrattini p G
  let πΦ := QuotientGroup.mk' Φ
  have hcommΦ : IsMulCommutative (G ⧸ Φ) := isMulCommutative_quotient_proPFrattini hp
  have hexpΦ : ∀ u : G ⧸ Φ, u ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp exponent_quotient_proPFrattini_dvd
  have _ : IsClosed (Φ : Set G) := isClosed_proPFrattini
  let _ : CompactSpace (G ⧸ Φ) := Quotient.compactSpace
  let _ : TotallyDisconnectedSpace (G ⧸ Φ) := TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  let f : Fin p × Fin p → G ⧸ Φ := fun ab ↦ πΦ (x ^ ab.1.1 * y ^ ab.2.1)
  have hf_surj : Function.Surjective f := by
    let H₀ : Subgroup G :=
      { carrier := {w | πΦ w ∈ Set.range f}
        one_mem' := ⟨(⟨0, hp.pos⟩, ⟨0, hp.pos⟩), by simp [f]⟩
        mul_mem' := by
          rintro w₁ w₂ ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩
          refine ⟨(⟨(a₁.1 + a₂.1) % p, Nat.mod_lt _ hp.pos⟩,
            ⟨(b₁.1 + b₂.1) % p, Nat.mod_lt _ hp.pos⟩), ?_⟩
          have hpow_mod : ∀ (z : G ⧸ Φ) (k : ℕ), z ^ (k % p) = z ^ k := fun z k ↦ by
            conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hexpΦ z, one_pow, one_mul]
          change πΦ (x ^ ((a₁.1 + a₂.1) % p) * y ^ ((b₁.1 + b₂.1) % p)) = πΦ (w₁ * w₂)
          rw [map_mul, map_mul, ← h₁, ← h₂]
          simp only [f, map_mul, map_pow, hpow_mod, pow_add]
          rw [mul_assoc, ← mul_assoc (πΦ x ^ a₂.1), hcommΦ.is_comm.comm (πΦ x ^ a₂.1),
            mul_assoc, ← mul_assoc]
        inv_mem' := by
          rintro w ⟨⟨a, b⟩, hw⟩
          refine ⟨(⟨(p - a.1) % p, Nat.mod_lt _ hp.pos⟩,
            ⟨(p - b.1) % p, Nat.mod_lt _ hp.pos⟩), ?_⟩
          have hpow_inv : ∀ (z : G ⧸ Φ) (k : Fin p), z ^ ((p - k.1) % p) = (z ^ k.1)⁻¹ := by
            intro z k
            have hmod : z ^ ((p - k.1) % p) = z ^ (p - k.1) := by
              conv_rhs => rw [← Nat.div_add_mod (p - k.1) p, pow_add, pow_mul, hexpΦ z,
                one_pow, one_mul]
            rw [hmod, eq_inv_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel k.isLt.le, hexpΦ z]
          change πΦ (x ^ ((p - a.1) % p) * y ^ ((p - b.1) % p)) = πΦ w⁻¹
          rw [map_inv, ← hw]
          simp only [f, map_mul, map_pow, hpow_inv, mul_inv_rev]
          exact hcommΦ.is_comm.comm _ _ }
    have hH₀_closed : IsClosed (H₀ : Set G) :=
      (Set.finite_range f).isClosed.preimage QuotientGroup.continuous_mk
    have hH₀_top : (⊤ : Subgroup G) ≤ H₀ := by
      rw [← hgen]
      refine Subgroup.topologicalClosure_minimal _ ?_ hH₀_closed
      rw [Subgroup.closure_le]
      rintro z (hz | hz)
      · rw [hz]
        refine ⟨(⟨1 % p, Nat.mod_lt _ hp.pos⟩, ⟨0, hp.pos⟩), ?_⟩
        have hx1 : (πΦ x) ^ (1 % p) = πΦ x := by
          conv_rhs => rw [← pow_one (πΦ x), ← Nat.div_add_mod 1 p, pow_add, pow_mul,
            hexpΦ (πΦ x), one_pow, one_mul]
        simp [f, hx1]
      · rw [hz]
        refine ⟨(⟨0, hp.pos⟩, ⟨1 % p, Nat.mod_lt _ hp.pos⟩), ?_⟩
        have hy1 : (πΦ y) ^ (1 % p) = πΦ y := by
          conv_rhs => rw [← pow_one (πΦ y), ← Nat.div_add_mod 1 p, pow_add, pow_mul,
            hexpΦ (πΦ y), one_pow, one_mul]
        simp [f, hy1]
    intro u
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
    exact hH₀_top (Subgroup.mem_top g)
  let _ : Finite (G ⧸ Φ) := Finite.of_surjective f hf_surj
  let _ : Fintype (G ⧸ Φ) := Fintype.ofFinite _
  have hcard_le : Nat.card (G ⧸ Φ) ≤ p ^ 2 := by
    rw [Nat.card_eq_fintype_card]
    calc
      Fintype.card (G ⧸ Φ) ≤ Fintype.card (Fin p × Fin p) :=
        Fintype.card_le_of_surjective f hf_surj
      _ = p ^ 2 := by simp [sq]
  have hexp_ZMod : Monoid.exponent (Multiplicative (Fin 2 → ZMod p)) ∣ p :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun u ↦ Multiplicative.toAdd.injective
      (funext fun i ↦ by simp [CharP.cast_eq_zero])
  have hΦ_le_ker : Φ ≤ ψ.ker :=
    proPFrattini_le_ker_of_exponent_dvd hp ψ (isClosed_singleton.preimage hψ_cont) hexp_ZMod
  let qKer : G ⧸ Φ →* G ⧸ ψ.ker := QuotientGroup.map Φ ψ.ker (MonoidHom.id _) hΦ_le_ker
  have hqKer_surj : Function.Surjective qKer := fun u ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
    exact ⟨(g : G ⧸ Φ), rfl⟩
  let _ : Finite (G ⧸ ψ.ker) := Finite.of_surjective qKer hqKer_surj
  let _ : Fintype (G ⧸ ψ.ker) := Fintype.ofFinite _
  have hcard_ge : p ^ 2 ≤ Nat.card (G ⧸ Φ) := by
    have heq_card : Nat.card (G ⧸ ψ.ker) = Nat.card (Multiplicative (Fin 2 → ZMod p)) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
    have hcard_target : Nat.card (Multiplicative (Fin 2 → ZMod p)) = p ^ 2 := by
      simp [ZMod.card, sq]
    rw [← hcard_target, ← heq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective qKer hqKer_surj
  exact le_antisymm hcard_le hcard_ge

private lemma twoGenCommSet_eq_map_derived_Q (p : ℕ) [Fact p.Prime] :
    (twoGenCommSet Set.univ (QuotientGroup.mk' (centerByMetabelianKernel p) (genX p))
      (QuotientGroup.mk' (centerByMetabelianKernel p) (genY p))) =
      ((derivedSubgroup p).map (QuotientGroup.mk' (centerByMetabelianKernel p)) :
        Set (FreeCentreByMetabelianProP p)) := by
  let Q := centerByMetabelianKernel p
  let qQ := QuotientGroup.mk' Q
  have hgenQ : (Subgroup.closure ({qQ (genX p), qQ (genY p)} :
      Set (FreeCentreByMetabelianProP p))).topologicalClosure = ⊤ :=
    topologicalClosure_pair_eq_top_of_surjective (topologicalClosure_closure_genX_genY p)
      qQ QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective Q)
  have hcomm_eq : (derivedSubgroup p).map qQ =
      ⁅(⊤ : Subgroup (FreeCentreByMetabelianProP p)),
        (⊤ : Subgroup (FreeCentreByMetabelianProP p))⁆ := by
    rw [derivedSubgroup_eq_commutator_top, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective qQ (QuotientGroup.mk'_surjective Q)]
  rw [← Subgroup.coe_top]
  rw [← twoGenCommSet_eq_commutator (isProP_freeCentreByMetabelianProP p) hgenQ ⊤ isClosed_univ,
    ← hcomm_eq]

private lemma two_mul_one_sub_sq_ne_zero (p : ℕ) [Fact p.Prime] :
    (2 : IwasawaAlgebraTwo p) *
      (1 - (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)) ^ 2) ≠ 0 := by
  intro h0
  have h1 := congrArg (iwasawaTwoMvPowerSeriesEquiv p) h0
  rw [map_mul, map_ofNat, map_sub, map_one, map_pow, xBar_def, iwasawaTwoMvPowerSeriesEquiv_genX,
    map_zero] at h1
  have h1' : (2 : ℕ) • (-((2 : ℕ) • MvPowerSeries.X (0 : Fin 2)) - MvPowerSeries.X 0 ^ 2) =
      (0 : MvPowerSeries (Fin 2) ℤ_[p]) := by
    calc
      (2 : ℕ) • (-((2 : ℕ) • MvPowerSeries.X (0 : Fin 2)) - MvPowerSeries.X 0 ^ 2)
          = 2 * (1 - (1 + MvPowerSeries.X (0 : Fin 2)) ^ 2) := by
        simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
      _ = 0 := h1
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)) h1'
  have hcX : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)
      (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) = 0 := by
    rw [MvPowerSeries.coeff_X]
    split_ifs with he
    · exfalso; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) he; simp at this
    · rfl
  have hcX2 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)
      ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p]) ^ 2) = 1 := by
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same]
  rw [map_nsmul, map_sub, map_neg, map_nsmul, hcX, hcX2, map_zero] at hc
  simp only [nsmul_zero, neg_zero, zero_sub] at hc
  norm_num at hc

/-- **Axiom $\sigma$ for `FreeCentreByMetabelianProP p` (`F/Q`)**:
`A1 ⊓ A2 ⊓ A3 ⊓ A4` (`main.tex` lines 187–200). -/
@[expose] def centreByMetabelianProPSentence (p : ℕ) : Language.group.Sentence :=
  twoGenRankSentence p ⊓ quotientCenterSentence (metabelianFASentence p) ⊓
    centerSqNeOneSentence ⊓ axiomA4Sentence p

theorem centreByMetabelianProPSentence_def (p : ℕ) :
    centreByMetabelianProPSentence p =
      twoGenRankSentence p ⊓ quotientCenterSentence (metabelianFASentence p) ⊓
        centerSqNeOneSentence ⊓ axiomA4Sentence p := rfl

/-- **Characterizing sentence for `FreeCentreByMetabelianProP p` (`F/Q`) among profinite groups**:
`τ ⊓ σ ⊓ γ` (`main.tex` lines 246–255). -/
@[expose] def centreByMetabelianFASentence (p : ℕ) : Language.group.Sentence :=
  quotientCenterSentence (metabelianFASentence p) ⊓ centreByMetabelianProPSentence p ⊓
    gammaSentence

theorem centreByMetabelianFASentence_def (p : ℕ) :
    centreByMetabelianFASentence p =
      quotientCenterSentence (metabelianFASentence p) ⊓ centreByMetabelianProPSentence p ⊓
        gammaSentence := rfl

/-- **Forward direction of the first claim of Theorem `\ref{mainthm}` (`main.tex` lines 178–203,
246–255)**: `FreeCentreByMetabelianProP p` satisfies `centreByMetabelianFASentence p`. -/
theorem realize_centreByMetabelianFASentence_freeCentreByMetabelianProP
    (p : ℕ) [Fact p.Prime] :
    let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
    FreeCentreByMetabelianProP p ⊨ centreByMetabelianFASentence p := by
  let _ := TauCeti.Group.structureOfGroup (FreeCentreByMetabelianProP p)
  let Q := centerByMetabelianKernel p
  let qQ : freeProPTwo p →* FreeCentreByMetabelianProP p := QuotientGroup.mk' Q
  have hqQ_cont : Continuous qQ := QuotientGroup.continuous_mk
  have hqQ_surj : Function.Surjective qQ := QuotientGroup.mk'_surjective Q
  let xQ : FreeCentreByMetabelianProP p := qQ (genX p)
  let yQ : FreeCentreByMetabelianProP p := qQ (genY p)
  have hgenQ :
      (Subgroup.closure ({xQ, yQ} : Set (FreeCentreByMetabelianProP p))).topologicalClosure = ⊤ :=
    topologicalClosure_pair_eq_top_of_surjective (topologicalClosure_closure_genX_genY p)
      qQ hqQ_cont hqQ_surj
  have hA2 : FreeCentreByMetabelianProP p ⊨ quotientCenterSentence (metabelianFASentence p) := by
    rw [realize_quotientCenterSentence_iff]
    exact (realize_sentence_of_mulEquiv (equivCenterQuotientFreeMetabelian p).toMulEquiv
      (metabelianFASentence p)).mpr (realize_metabelianFASentence_freeMetabelianProP p)
  have hA1 : FreeCentreByMetabelianProP p ⊨ twoGenRankSentence p := by
    let qAbQ : FreeCentreByMetabelianProP p →* AbelianQuot p :=
      QuotientGroup.lift Q (QuotientGroup.mk' (derivedSubgroup p))
        (fun d hd ↦ (QuotientGroup.eq_one_iff d).mpr
          (secondDerivedSubgroup_le_derivedSubgroup p
            (centerByMetabelianKernel_le_secondDerivedSubgroup p hd)))
    have hqAbQ_cont : Continuous qAbQ := continuous_quot_lift _ QuotientGroup.continuous_mk
    have hqAbQ_surj : Function.Surjective qAbQ := fun z ↦ by
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective z
      exact ⟨qQ f, rfl⟩
    let toZModFun : (Fin 2 → ℤ_[p]) →+ (Fin 2 → ZMod p) :=
      { toFun := fun v i ↦ PadicInt.toZMod (v i)
        map_zero' := by ext i; simp
        map_add' := fun u v ↦ by ext i; simp }
    let toZMod2 : AbelianQuot p →* Multiplicative (Fin 2 → ZMod p) :=
      (AddMonoidHom.toMultiplicative toZModFun).comp (abelianQuotTopEquiv p).toMonoidHom
    let ψ : FreeCentreByMetabelianProP p →* Multiplicative (Fin 2 → ZMod p) := toZMod2.comp qAbQ
    have hψ_cont : Continuous ψ := by
      have h1 : Continuous (AddMonoidHom.toMultiplicative toZModFun) :=
        continuous_ofAdd.comp (continuous_pi fun i ↦
          PadicInt.continuous_toZMod.comp ((continuous_apply i).comp continuous_toAdd))
      exact (h1.comp (abelianQuotTopEquiv p).continuous).comp hqAbQ_cont
    have hψ_surj : Function.Surjective ψ := by
      intro v
      let w : Fin 2 → ℤ_[p] := fun i ↦ ((v.toAdd i).val : ℤ_[p])
      obtain ⟨z, hz⟩ := (abelianQuotTopEquiv p).surjective (Multiplicative.ofAdd w)
      obtain ⟨g, rfl⟩ := hqAbQ_surj z
      refine ⟨g, Multiplicative.toAdd.injective (funext fun i ↦ ?_)⟩
      have hto : (ψ g).toAdd i = toZModFun (abelianQuotTopEquiv p (qAbQ g)).toAdd i := rfl
      rw [hto, hz, toAdd_ofAdd]
      simp [toZModFun, w]
    have hcard := card_quotient_proPFrattini_eq_sq hgenQ ψ hψ_cont hψ_surj
    exact realize_twoGenRankSentence_of_isProP_twoGen (isProP_freeCentreByMetabelianProP p)
      hgenQ hcard
  have hA3 : FreeCentreByMetabelianProP p ⊨ centerSqNeOneSentence := by
    rw [realize_centerSqNeOneSentence_iff]
    let u := commU p
    have huD : u ∈ derivedSubgroup p :=
      Subgroup.le_topologicalClosure _
        (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    let ux := commElem u (genX p)
    have huxD : ux ∈ derivedSubgroup p :=
      Subgroup.le_topologicalClosure _
        (commElem_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top _))
    let w := commElem u ux
    have hwD₂ : w ∈ secondDerivedSubgroup p :=
      Subgroup.le_topologicalClosure _ (commElem_mem_commutator huD huxD)
    refine ⟨qQ w, (center_freeCentreByMetabelianProP_eq p).symm ▸ ⟨w, hwD₂, rfl⟩, ?_⟩
    intro hsq
    have hw2Q : w ^ 2 ∈ Q := by
      rw [← QuotientGroup.eq_one_iff]
      change qQ (w ^ 2) = 1
      rw [map_pow, sq]
      exact hsq
    have hw2_comm : w ^ 2 ∈ ⁅secondDerivedSubgroup p, (⊤ : Subgroup (freeProPTwo p))⁆ := by
      rwa [← centerByMetabelianKernel_eq_commutator p]
    let m_w : Additive (QuotientD2D3 p) := Additive.ofMul (QuotientGroup.mk ⟨w, hwD₂⟩)
    have hm2 : Additive.ofMul (QuotientGroup.mk ⟨w ^ 2,
        (secondDerivedSubgroup p).pow_mem hwD₂ 2⟩ : QuotientD2D3 p) = m_w + m_w := by
      have hpow : (⟨w ^ 2, (secondDerivedSubgroup p).pow_mem hwD₂ 2⟩ : secondDerivedSubgroup p) =
          ⟨w, hwD₂⟩ * ⟨w, hwD₂⟩ := Subtype.ext (sq w)
      rw [hpow, QuotientGroup.mk_mul, ofMul_mul]
    have haug2 : augPi p (kzTheta p (m_w + m_w)) = 0 := by
      rw [← hm2]
      obtain ⟨c₁, c₂, hc⟩ := commutator_quotientD2D3_eq p (w ^ 2) hw2_comm
      exact (augPi_kzTheta_eq_zero_iff p _).mpr ⟨c₁, c₂, hc⟩
    have hr1 : (freeCyclicActionEquiv p).symm
        (Additive.ofMul (QuotientGroup.mk ⟨u, huD⟩ : QuotientD1D2 p)) = 1 :=
      (freeCyclicActionEquiv p).injective (by simp [freeCyclicActionEquiv_apply, uBar_def, u])
    have hr2 : (freeCyclicActionEquiv p).symm
        (Additive.ofMul (QuotientGroup.mk ⟨ux, huxD⟩ : QuotientD1D2 p)) =
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1 := by
      let _ := moduleQuotientD1D2 p
      apply (freeCyclicActionEquiv p).injective
      rw [(freeCyclicActionEquiv p).apply_symm_apply, freeCyclicActionEquiv_apply,
        sub_smul, one_smul, moduleQuotientD1D2_of_smul, xBar_def, uBar_def]
      apply Additive.toMul.injective
      simp only [sub_eq_add_neg, toMul_ofMul, toMul_add, toMul_neg, Additive.toMul_smul]
      rw [smul_quotientD1D2_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      apply Subgroup.mem_subgroupOf.mpr
      have hid : (ux)⁻¹ * ((conjD1 p (genX p) ⟨u, huD⟩ : freeProPTwo p) * u⁻¹) =
          commElem (conjD1 p (genX p) ⟨u, huD⟩ : freeProPTwo p) u⁻¹ := by
        have hcj : (conjD1 p (genX p) ⟨u, huD⟩ : freeProPTwo p) = (genX p)⁻¹ * u * genX p := rfl
        dsimp only [ux]
        rw [hcj, commElem_def, commElem_def]
        group
      change (ux)⁻¹ * ((conjD1 p (genX p) ⟨u, huD⟩ : freeProPTwo p) * u⁻¹) ∈
        secondDerivedSubgroup p
      rw [hid]
      exact Subgroup.le_topologicalClosure _
        (commElem_mem_commutator (conjD1 p (genX p) ⟨u, huD⟩).2 ((derivedSubgroup p).inv_mem huD))
    have hmw_eq : commBracket p 1 (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) =
        m_w := by
      have hcb : commBracket p 1 (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) =
          commBracket p
            ((freeCyclicActionEquiv p).symm
              (Additive.ofMul (QuotientGroup.mk ⟨u, huD⟩ : QuotientD1D2 p)))
            ((freeCyclicActionEquiv p).symm
              (Additive.ofMul (QuotientGroup.mk ⟨ux, huxD⟩ : QuotientD1D2 p))) := by
        rw [hr1, hr2]
      rw [hcb]
      exact commBracket_eq_of_mk p (w₁ := ⟨u, huD⟩) (w₂ := ⟨ux, huxD⟩)
        ((freeCyclicActionEquiv p).apply_symm_apply _).symm
        ((freeCyclicActionEquiv p).apply_symm_apply _).symm
    have haug_mw : augPi p (kzTheta p m_w) =
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)⁻¹ -
          completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) := by
      rw [← hmw_eq, augPi_kzTheta_commBracket, one_mul, map_sub, map_one, starInv_of, mul_one]
      abel
    rw [map_add, map_add, haug_mw, ← two_mul] at haug2
    have hprod : (2 : IwasawaAlgebraTwo p) *
        (1 - (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)) ^ 2) = 0 := by
      have hmul := congrArg (· * completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)) haug2
      have hinv : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p)⁻¹ *
          completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      rw [zero_mul, mul_assoc, sub_mul, hinv, ← sq] at hmul
      exact hmul
    exact two_mul_one_sub_sq_ne_zero p hprod
  have hA4 : FreeCentreByMetabelianProP p ⊨ axiomA4Sentence p := by
    rw [realize_axiomA4Sentence_iff]
    intro x' y' hbasis a ha hua haZ c hc
    have hgen' :
        (Subgroup.closure ({x', y'} : Set (FreeCentreByMetabelianProP p))).topologicalClosure =
          ⊤ :=
      topologicalClosure_eq_top_of_realize_twoGenBasisFormula
        (isProP_freeCentreByMetabelianProP p) hbasis
    let fPair : Fin 2 → FreeCentreByMetabelianProP p := fun i ↦ if i = 0 then x' else y'
    let φ : freeProPTwo p →ₜ* FreeCentreByMetabelianProP p :=
      freeProP.lift (isProP_freeCentreByMetabelianProP p) fPair
    have hφX : φ (genX p) = x' := by simp [φ, fPair, genX_def]
    have hφY : φ (genY p) = y' := by simp [φ, fPair, genY_def]
    have hφ_surj : Function.Surjective φ := by
      have hrange : Set.range fPair = {x', y'} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
          fPair]
        exact ⟨by rintro (rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
      have hdense : Dense ((Subgroup.closure (Set.range fPair) :
          Subgroup (FreeCentreByMetabelianProP p)) : Set (FreeCentreByMetabelianProP p)) := by
        rw [hrange, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hgen',
          Subgroup.coe_top]
      exact freeProP.lift_surjective (isProP_freeCentreByMetabelianProP p) hdense
    have hD_le : derivedSubgroup p ≤ ((derivedSubgroup p).map qQ).comap φ.toMonoidHom := by
      have hD_cl : IsClosed (((derivedSubgroup p).map qQ :
          Subgroup (FreeCentreByMetabelianProP p)) : Set (FreeCentreByMetabelianProP p)) := by
        have himg : ((derivedSubgroup p).map qQ : Set (FreeCentreByMetabelianProP p)) =
            twoGenCommSet Set.univ xQ yQ := (twoGenCommSet_eq_map_derived_Q p).symm
        rw [himg]
        exact twoGenCommSet_isClosed_of_isClosed ⊤ isClosed_univ xQ yQ
      refine Subgroup.topologicalClosure_minimal _ ?_ (hD_cl.preimage φ.continuous)
      rw [Subgroup.commutator_le]
      intro g₁ _ g₂ _
      obtain ⟨w₁, hw₁⟩ := hqQ_surj (φ g₁)
      obtain ⟨w₂, hw₂⟩ := hqQ_surj (φ g₂)
      change φ ⁅g₁, g₂⁆ ∈ (derivedSubgroup p).map qQ
      rw [map_commutatorElement, ← hw₁, ← hw₂, ← map_commutatorElement]
      exact ⟨⁅w₁, w₂⁆, Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)), rfl⟩
    have hD₂_le : secondDerivedSubgroup p ≤
        (Subgroup.center (FreeCentreByMetabelianProP p)).comap φ.toMonoidHom := by
      refine Subgroup.topologicalClosure_minimal _ ?_
        (Subgroup.isClosed_center.preimage φ.continuous)
      rw [Subgroup.commutator_le]
      intro d₁ hd₁ d₂ hd₂
      obtain ⟨u₁, hu₁, hu₁eq⟩ := hD_le hd₁
      obtain ⟨u₂, hu₂, hu₂eq⟩ := hD_le hd₂
      rw [Subgroup.mem_comap, map_commutatorElement]
      rw [← hu₁eq, ← hu₂eq, ← map_commutatorElement, center_freeCentreByMetabelianProP_eq p]
      exact ⟨⁅u₁, u₂⁆, Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator hu₁ hu₂), rfl⟩
    have hQ_le : Q ≤ φ.toMonoidHom.ker := by
      refine Subgroup.topologicalClosure_minimal _ ?_ φ.isClosed_ker
      rw [Subgroup.commutator_le]
      intro w hw g _
      have hwZ : φ w ∈ Subgroup.center (FreeCentreByMetabelianProP p) := hD₂_le hw
      rw [MonoidHom.mem_ker]
      change φ ⁅w, g⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact ((Subgroup.mem_center_iff.mp hwZ) (φ g)).symm
    let αHom : FreeCentreByMetabelianProP p →ₜ* FreeCentreByMetabelianProP p :=
      φ.quotientLift Q hQ_le
    have hα_surj : Function.Surjective αHom := fun z ↦ by
      obtain ⟨f, rfl⟩ := hφ_surj z
      exact ⟨qQ f, ContinuousMonoidHom.quotientLift_mk φ Q hQ_le f⟩
    have htfg : IsTopologicallyFinitelyGenerated (FreeCentreByMetabelianProP p) :=
      ((Set.finite_singleton yQ).insert xQ).isTopologicallyFinitelyGenerated hgenQ
    let α : FreeCentreByMetabelianProP p ≃ₜ* FreeCentreByMetabelianProP p :=
      htfg.continuousMulEquivOfSurjective αHom.continuous hα_surj
    have hαX : α xQ = x' := by
      dsimp only [α]
      rw [IsTopologicallyFinitelyGenerated.continuousMulEquivOfSurjective_apply]
      exact (ContinuousMonoidHom.quotientLift_mk φ Q hQ_le (genX p)).trans hφX
    have hαY : α yQ = y' := by
      dsimp only [α]
      rw [IsTopologicallyFinitelyGenerated.continuousMulEquivOfSurjective_apply]
      exact (ContinuousMonoidHom.quotientLift_mk φ Q hQ_le (genY p)).trans hφY
    have hα_u : α (qQ (commU p)) = commElem y' x' := by
      rw [commU_def, map_commElem]
      change α (commElem yQ xQ) = commElem y' x'
      simp only [commElem_def, map_mul, map_inv, hαX, hαY]
    have hα_symm_mem : ∀ w ∈ twoGenCommSet Set.univ x' y',
        ∃ d ∈ derivedSubgroup p, qQ d = α.symm w := by
      intro w hw
      have hw' : α.symm w ∈ twoGenCommSet Set.univ xQ yQ := by
        obtain ⟨g₁, _, g₂, _, rfl⟩ := hw
        refine ⟨α.symm g₁, trivial, α.symm g₂, trivial, ?_⟩
        simp only [map_mul, commElem_def, map_inv, ← hαX, ← hαY,
          ContinuousMulEquiv.symm_apply_apply]
      rw [twoGenCommSet_eq_map_derived_Q p] at hw'
      exact hw'
    obtain ⟨da, hdaD, hda_eq⟩ := hα_symm_mem a ha
    obtain ⟨dc, hdcD, hdc_eq⟩ := hα_symm_mem c hc
    have hda_C : da ∈ subgroupC p := by
      rw [← centralizer_commU_mod_Q_iff_subgroupC p hdaD]
      apply (QuotientGroup.eq_one_iff _).mp
      change qQ (commElem (commU p) da) = 1
      rw [map_commElem, hda_eq, commElem_def]
      apply α.injective
      simp only [map_mul, map_inv, map_one, ContinuousMulEquiv.apply_symm_apply, hα_u]
      calc
        (commElem y' x')⁻¹ * a⁻¹ * commElem y' x' * a =
            (commElem y' x')⁻¹ * a⁻¹ * (commElem y' x' * a) := by simp [mul_assoc]
        _ = (commElem y' x')⁻¹ * a⁻¹ * (a * commElem y' x') := by rw [hua]
        _ = 1 := by group
    have hda_not_D₂ : da ∉ secondDerivedSubgroup p := fun hmem ↦ haZ <| by
      have ha_eq : a = α (qQ da) := by
        rw [hda_eq, ContinuousMulEquiv.apply_symm_apply]
      have hqZ : qQ da ∈ Subgroup.center (FreeCentreByMetabelianProP p) :=
        (center_freeCentreByMetabelianProP_eq p).symm ▸ ⟨da, hmem, rfl⟩
      rw [ha_eq, Subgroup.mem_center_iff]
      intro z
      obtain ⟨z₀, rfl⟩ := α.surjective z
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hqZ) z₀]
    have hcomm_ac : a * c = c * a ↔ commElem da dc ∈ Q := by
      have ha_eq : a = α (qQ da) := by rw [hda_eq, ContinuousMulEquiv.apply_symm_apply]
      have hc_eq : c = α (qQ dc) := by rw [hdc_eq, ContinuousMulEquiv.apply_symm_apply]
      constructor
      · intro h
        apply (QuotientGroup.eq_one_iff _).mp
        change qQ (commElem da dc) = 1
        rw [map_commElem, commElem_def]
        have h' : qQ da * qQ dc = qQ dc * qQ da :=
          α.injective (by simpa [← ha_eq, ← hc_eq] using h)
        calc
          (qQ da)⁻¹ * (qQ dc)⁻¹ * qQ da * qQ dc =
              (qQ da)⁻¹ * (qQ dc)⁻¹ * (qQ da * qQ dc) := by simp [mul_assoc]
          _ = (qQ da)⁻¹ * (qQ dc)⁻¹ * (qQ dc * qQ da) := by rw [h']
          _ = 1 := by group
      · intro hQ
        have h1 : qQ (commElem da dc) = 1 := (QuotientGroup.eq_one_iff _).mpr hQ
        rw [map_commElem, commElem_def] at h1
        have h' : qQ da * qQ dc = qQ dc * qQ da := by
          calc
            qQ da * qQ dc = qQ da * qQ dc * ((qQ da)⁻¹ * (qQ dc)⁻¹ * qQ da * qQ dc)⁻¹ := by
              rw [h1, inv_one, mul_one]
            _ = qQ dc * qQ da := by group
        have h'' := congrArg α h'
        rwa [map_mul, map_mul, ← ha_eq, ← hc_eq] at h''
    have hcomm_uc : commElem y' x' * c = c * commElem y' x' ↔ commElem (commU p) dc ∈ Q := by
      have hc_eq : c = α (qQ dc) := by rw [hdc_eq, ContinuousMulEquiv.apply_symm_apply]
      constructor
      · intro h
        apply (QuotientGroup.eq_one_iff _).mp
        change qQ (commElem (commU p) dc) = 1
        rw [map_commElem, commElem_def]
        have h' : qQ (commU p) * qQ dc = qQ dc * qQ (commU p) :=
          α.injective (by simpa [← hα_u, ← hc_eq] using h)
        calc
          (qQ (commU p))⁻¹ * (qQ dc)⁻¹ * qQ (commU p) * qQ dc =
              (qQ (commU p))⁻¹ * (qQ dc)⁻¹ * (qQ (commU p) * qQ dc) := by simp [mul_assoc]
          _ = (qQ (commU p))⁻¹ * (qQ dc)⁻¹ * (qQ dc * qQ (commU p)) := by rw [h']
          _ = 1 := by group
      · intro hQ
        have h1 : qQ (commElem (commU p) dc) = 1 := (QuotientGroup.eq_one_iff _).mpr hQ
        rw [map_commElem, commElem_def] at h1
        have h' : qQ (commU p) * qQ dc = qQ dc * qQ (commU p) := by
          calc
            qQ (commU p) * qQ dc =
                qQ (commU p) * qQ dc *
                  ((qQ (commU p))⁻¹ * (qQ dc)⁻¹ * qQ (commU p) * qQ dc)⁻¹ := by
              rw [h1, inv_one, mul_one]
            _ = qQ dc * qQ (commU p) := by group
        have h'' := congrArg α h'
        rwa [map_mul, map_mul, hα_u, ← hc_eq] at h''
    rw [hcomm_ac, hcomm_uc, centralizer_mod_Q_iff_subgroupC p hda_C hda_not_D₂ hdcD,
      centralizer_commU_mod_Q_iff_subgroupC p hdcD]
  have hGamma : FreeCentreByMetabelianProP p ⊨ gammaSentence := by
    rw [realize_gammaSentence_iff]
    refine ⟨xQ, yQ, fun z hz ↦ ?_⟩
    rw [center_freeCentreByMetabelianProP_eq p] at hz
    obtain ⟨d, hd, rfl⟩ := hz
    rw [twoGenCommSet_eq_map_derived_Q p]
    exact ⟨d, secondDerivedSubgroup_le_derivedSubgroup p hd, rfl⟩
  rw [centreByMetabelianFASentence_def, centreByMetabelianProPSentence_def]
  simp only [Sentence.realize_inf]
  exact ⟨⟨hA2, ⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩⟩, hGamma⟩

end CentreByMetabelianStructure

/-! ### 3. Reverse Direction and Finite Axiomatizability of $F/Q$ -/

section CentreByMetabelianReverse

private lemma exists_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ k m : ℕ, n = p ^ k * m ∧ Nat.Coprime m p
  | n, hn => by
    by_cases hdvd : p ∣ n
    · obtain ⟨n', rfl⟩ := hdvd
      have hn' : 0 < n' := Nat.pos_of_mul_pos_left hn
      have hlt : n' < p * n' := lt_mul_of_one_lt_left hn' hp.one_lt
      obtain ⟨k, m, hk, hcop⟩ := exists_pow_mul_coprime hp n' hn'
      refine ⟨k + 1, m, ?_, hcop⟩
      rw [pow_succ', mul_assoc, ← hk]
    · exact ⟨0, n, by simp, (hp.coprime_iff_not_dvd.mpr hdvd).symm⟩

private lemma isProP_of_quotient_center_isProP_and_center_le_commutator
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hGZ : IsProP p (G ⧸ Subgroup.center G))
    (hZcomm : Subgroup.center G ≤ commutator G) :
    IsProP p G := by
  have hp : p.Prime := Fact.out
  rw [isProP_iff]
  intro U
  let Q := G ⧸ U.toSubgroup
  let π := QuotientGroup.mk' U.toSubgroup
  let _ : Finite Q := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have hdiscQ : DiscreteTopology Q := QuotientGroup.discreteTopology U.isOpen
  let Z_Q : Subgroup Q := (Subgroup.center G).map π
  have hZQ_center : Z_Q ≤ Subgroup.center Q := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup q
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hz) g]
  have hZQ_norm : Z_Q.Normal := ⟨fun z hz q ↦ by
    have hzq := (Subgroup.mem_center_iff.mp (hZQ_center hz)) q
    rwa [hzq, mul_inv_cancel_right]⟩
  have hQZ_p : IsPGroup p (Q ⧸ Z_Q) := by
    let ψ : G ⧸ Subgroup.center G →* Q ⧸ Z_Q :=
      QuotientGroup.lift (Subgroup.center G) ((QuotientGroup.mk' Z_Q).comp π) fun z hz ↦
        (QuotientGroup.eq_one_iff _).mpr ⟨z, hz, rfl⟩
    have hψ_surj : Function.Surjective ψ :=
      fun w ↦ by
        obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective w
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup q
        exact ⟨(g : G ⧸ Subgroup.center G), rfl⟩
    have hψ_cont : Continuous ψ :=
      continuous_quot_lift _ (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk)
    exact isProP_iff_isPGroup.mp (hGZ.of_surjective ψ hψ_cont hψ_surj)
  let A : Subgroup Q :=
    { carrier := {z : Q | z ∈ Z_Q ∧ Nat.Coprime (orderOf z) p}
      one_mem' := ⟨Z_Q.one_mem, by simp⟩
      mul_mem' := fun {a b} ⟨haZ, ha_cop⟩ ⟨hbZ, hb_cop⟩ ↦ by
        refine ⟨Z_Q.mul_mem haZ hbZ, ?_⟩
        have hcomm : Commute a b := ((Subgroup.mem_center_iff.mp (hZQ_center haZ)) b).symm
        exact (Nat.Coprime.mul_left ha_cop hb_cop).coprime_dvd_left
          hcomm.orderOf_mul_dvd_mul_orderOf
      inv_mem' := fun {a} ⟨haZ, ha_cop⟩ ↦ ⟨Z_Q.inv_mem haZ, by rwa [orderOf_inv]⟩ }
  have hAZ : A ≤ Z_Q := fun _ h ↦ h.1
  have hA_norm : A.Normal := ⟨fun a ha q ↦ by
    have haq := (Subgroup.mem_center_iff.mp (hZQ_center (hAZ ha))) q
    rwa [haq, mul_inv_cancel_right]⟩
  have hQA_p : IsPGroup p (Q ⧸ A) := by
    let φ : Q ⧸ A →* Q ⧸ Z_Q := QuotientGroup.map A Z_Q (MonoidHom.id Q) hAZ
    have hker_eq : φ.ker = Z_Q.map (QuotientGroup.mk' A) := by
      ext w
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective w
      have hmap : φ (QuotientGroup.mk q) = (q : Q ⧸ Z_Q) := rfl
      simp only [MonoidHom.mem_ker, hmap, QuotientGroup.eq_one_iff, Subgroup.mem_map,
        QuotientGroup.mk'_apply]
      constructor
      · intro hqZ; exact ⟨q, hqZ, rfl⟩
      · rintro ⟨z, hz, hzq⟩
        have hdiff : z⁻¹ * q ∈ A := QuotientGroup.eq.mp hzq
        rw [show q = z * (z⁻¹ * q) by group]
        exact Z_Q.mul_mem hz (hAZ hdiff)
    have hker_p : IsPGroup p φ.ker := by
      rw [hker_eq]
      rintro ⟨_, z, hzZ, rfl⟩
      obtain ⟨k, m, hk, hcop⟩ := exists_pow_mul_coprime hp (orderOf z) (orderOf_pos z)
      have hzpk_mem : z ^ p ^ k ∈ A := by
        refine ⟨Z_Q.pow_mem hzZ _, ?_⟩
        have hpow : (z ^ p ^ k) ^ m = 1 := by rw [← pow_mul, ← hk, pow_orderOf_eq_one]
        exact hcop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hpow)
      refine ⟨k, Subtype.ext ?_⟩
      change (QuotientGroup.mk' A z) ^ p ^ k = 1
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hzpk_mem
    have h := (hQZ_p.to_subgroup ⊤).comap_of_ker_isPGroup φ hker_p
    rw [Subgroup.comap_top] at h
    exact h.of_equiv Subgroup.topEquiv
  let P : Sylow p Q := default
  let qA := QuotientGroup.mk' A
  have hPmap_top : P.toSubgroup.map qA = ⊤ := by
    have hnot_dvd : ¬ p ∣ (P.toSubgroup.map qA).index := fun hdvd ↦
      P.not_dvd_index (hdvd.trans <| by
        rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective A)]
        exact Subgroup.index_dvd_of_le (Subgroup.le_comap_map qA P.toSubgroup))
    have hdvd_card : (P.toSubgroup.map qA).index ∣ Nat.card (Q ⧸ A) := by
      rw [← Subgroup.card_mul_index (P.toSubgroup.map qA)]
      exact dvd_mul_left _ _
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hQA_p
    rw [hr] at hdvd_card
    have hcop : Nat.Coprime (P.toSubgroup.map qA).index (p ^ r) :=
      (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right r
    have hidx1 : (P.toSubgroup.map qA).index = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd_card
    exact Subgroup.index_eq_one.mp hidx1
  have hPA_top : P.toSubgroup ⊔ A = ⊤ := by
    have hcomap : (P.toSubgroup.map qA).comap qA = ⊤ := by rw [hPmap_top]; rfl
    rwa [QuotientGroup.comap_map_mk', sup_comm] at hcomap
  have hP_norm : P.toSubgroup.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hPA_top]
    refine sup_le Subgroup.le_normalizer fun a ha ↦ ?_
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hax := (Subgroup.mem_center_iff.mp (hZQ_center (hAZ ha))) x
    rw [← hax, mul_inv_cancel_right]
  have hcomm_le_P : commutator Q ≤ P.toSubgroup := by
    rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    refine ⟨⟨fun u v ↦ ?_⟩⟩
    obtain ⟨q₁, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨q₂, rfl⟩ := QuotientGroup.mk_surjective v
    have hdecomp : ∀ q : Q, ∃ x ∈ P.toSubgroup, ∃ a ∈ A, q = x * a := fun q ↦ by
      have hq : qA q ∈ P.toSubgroup.map qA := by rw [hPmap_top]; exact Subgroup.mem_top _
      obtain ⟨x, hx, hxq⟩ := Subgroup.mem_map.mp hq
      have ha : x⁻¹ * q ∈ A := QuotientGroup.eq.mp hxq
      exact ⟨x, hx, x⁻¹ * q, ha, by group⟩
    obtain ⟨x₁, hx₁, a₁, ha₁, rfl⟩ := hdecomp q₁
    obtain ⟨x₂, hx₂, a₂, ha₂, rfl⟩ := hdecomp q₂
    have hqmk : ∀ x ∈ P.toSubgroup, ∀ a ∈ A,
        (QuotientGroup.mk (x * a) : Q ⧸ P.toSubgroup) = QuotientGroup.mk a := fun x hx a _ ↦ by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff x).mpr hx, one_mul]
    rw [hqmk x₁ hx₁ a₁ ha₁, hqmk x₂ hx₂ a₂ ha₂, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    exact ((Subgroup.mem_center_iff.mp (hZQ_center (hAZ ha₁))) a₂).symm
  have hA_le_P : A ≤ P.toSubgroup := by
    have hZQ_comm : Z_Q ≤ commutator Q := by
      have hmap : Z_Q ≤ (commutator G).map π := Subgroup.map_mono hZcomm
      have heq : (commutator G).map π = commutator Q := by
        change (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).map π =
          ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆
        rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective π
          (QuotientGroup.mk'_surjective U.toSubgroup)]
      exact hmap.trans heq.le
    exact hAZ.trans (hZQ_comm.trans hcomm_le_P)
  have hA_bot : A = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    obtain ⟨k, hk⟩ := P.isPGroup ⟨a, hA_le_P ha⟩
    have hpow : a ^ p ^ k = 1 := congrArg Subtype.val hk
    have hdvd : orderOf a ∣ p ^ k := orderOf_dvd_of_pow_eq_one hpow
    have hcop : Nat.Coprime (orderOf a) (p ^ k) := ha.2.pow_right k
    exact Subgroup.mem_bot.mpr
      (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd))
  have hQ_equiv : Q ≃* Q ⧸ A :=
    (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hA_bot.symm)
  exact hQA_p.of_equiv hQ_equiv.symm

private lemma mem_Q_of_mem_span_xy {p : ℕ} [Fact p.Prime] {d : freeProPTwo p}
    (hd : d ∈ secondDerivedSubgroup p)
    (h : let _ := moduleQuotientD2D3 p
      ∃ c₁ c₂ : Additive (QuotientD2D3 p),
        Additive.ofMul (QuotientGroup.mk ⟨d, hd⟩ : QuotientD2D3 p) =
          (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1) • c₁ +
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) - 1) • c₂) :
    d ∈ centerByMetabelianKernel p := by
  let _ := moduleQuotientD2D3 p
  obtain ⟨c₁, c₂, hc⟩ := h
  obtain ⟨q₁, hq₁⟩ := Additive.ofMul.surjective c₁
  obtain ⟨z₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨q₂, hq₂⟩ := Additive.ofMul.surjective c₂
  obtain ⟨z₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  have hcomm_mem : commElem (z₁ : freeProPTwo p) (genX p) *
      commElem (z₂ : freeProPTwo p) (genY p) ∈ secondDerivedSubgroup p :=
    (secondDerivedSubgroup p).mul_mem
      (centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₁.2 (Subgroup.mem_top _))))
      (centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₂.2 (Subgroup.mem_top _))))
  have heq_mod : (QuotientGroup.mk ⟨d, hd⟩ : QuotientD2D3 p) =
      QuotientGroup.mk ⟨commElem (z₁ : freeProPTwo p) (genX p) *
        commElem (z₂ : freeProPTwo p) (genY p), hcomm_mem⟩ := by
    apply Additive.ofMul.injective
    rw [hc, ← hq₁, ← hq₂, sub_smul, one_smul, sub_smul, one_smul,
      moduleQuotientD2D3_of_smul, moduleQuotientD2D3_of_smul]
    apply Additive.toMul.injective
    simp only [sub_eq_add_neg, toMul_ofMul, toMul_add, toMul_neg]
    rw [xBar_def, yBar_def]
    have hsingle : ∀ (w : secondDerivedSubgroup p) (f : freeProPTwo p)
        (hmem : commElem (w : freeProPTwo p) f ∈ secondDerivedSubgroup p),
        (f : AbelianQuot p) • (QuotientGroup.mk w : QuotientD2D3 p) *
          (QuotientGroup.mk w : QuotientD2D3 p)⁻¹ =
        QuotientGroup.mk ⟨commElem (w : freeProPTwo p) f, hmem⟩ := fun w f hmem ↦ by
      rw [smul_quotientD2D3_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      apply Subgroup.mem_subgroupOf.mpr
      have hid : ((conjD2 p f w : freeProPTwo p) * (w : freeProPTwo p)⁻¹)⁻¹ *
          commElem (w : freeProPTwo p) f =
          commElem (w : freeProPTwo p)⁻¹ (conjD2 p f w : freeProPTwo p) := by
        have hcj : (conjD2 p f w : freeProPTwo p) = f⁻¹ * (w : freeProPTwo p) * f := rfl
        rw [commElem_def, commElem_def, hcj]; group
      change ((conjD2 p f w : freeProPTwo p) * (w : freeProPTwo p)⁻¹)⁻¹ *
        commElem (w : freeProPTwo p) f ∈ thirdDerivedSubgroup p
      rw [hid]
      exact Subgroup.le_topologicalClosure _
        (commElem_mem_commutator ((secondDerivedSubgroup p).inv_mem w.2)
          (secondDerivedSubgroup_le_derivedSubgroup p (conjD2 p f w).2))
    change ((genX p : AbelianQuot p) • (QuotientGroup.mk z₁ : QuotientD2D3 p) *
        (QuotientGroup.mk z₁ : QuotientD2D3 p)⁻¹) *
      ((genY p : AbelianQuot p) • (QuotientGroup.mk z₂ : QuotientD2D3 p) *
        (QuotientGroup.mk z₂ : QuotientD2D3 p)⁻¹) =
      QuotientGroup.mk ⟨commElem (z₁ : freeProPTwo p) (genX p) *
        commElem (z₂ : freeProPTwo p) (genY p), hcomm_mem⟩
    rw [hsingle z₁ (genX p) _, hsingle z₂ (genY p) _, ← QuotientGroup.mk_mul]
    · rfl
    · exact centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₂.2 (Subgroup.mem_top _)))
    · exact centerByMetabelianKernel_le_secondDerivedSubgroup p
        (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₁.2 (Subgroup.mem_top _)))
  have hdiff : (commElem z₁.1 (genX p) * commElem z₂.1 (genY p))⁻¹ * d ∈
      thirdDerivedSubgroup p := by
    have h' := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp heq_mod.symm)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h'
  rw [show d = (commElem z₁.1 (genX p) * commElem z₂.1 (genY p)) *
      ((commElem z₁.1 (genX p) * commElem z₂.1 (genY p))⁻¹ * d) by group]
  exact (centerByMetabelianKernel p).mul_mem
    ((centerByMetabelianKernel p).mul_mem
      (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₁.2 (Subgroup.mem_top _)))
      (Subgroup.le_topologicalClosure _ (commElem_mem_commutator z₂.2 (Subgroup.mem_top _))))
    (thirdDerivedSubgroup_le_centerByMetabelianKernel p hdiff)

/-- **Reverse direction of the first claim of Theorem `\ref{mainthm}` (`main.tex` lines 203–264)**:
every profinite group `G` realizing `centreByMetabelianFASentence p` is topologically isomorphic to
`FreeCentreByMetabelianProP p` (`F / Q`). -/
theorem nonempty_continuousMulEquiv_freeCentreByMetabelianProP_of_realize
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : let _ := TauCeti.Group.structureOfGroup G; G ⊨ centreByMetabelianFASentence p) :
    Nonempty (G ≃ₜ* FreeCentreByMetabelianProP p) := by
  rw [centreByMetabelianFASentence_def, centreByMetabelianProPSentence_def] at hG
  simp only [Sentence.realize_inf] at hG
  obtain ⟨⟨hA2, ⟨⟨⟨hA1, _⟩, hA3⟩, hA4⟩⟩, hGamma⟩ := hG
  rw [realize_quotientCenterSentence_iff] at hA2
  obtain ⟨eGZ⟩ := nonempty_continuousMulEquiv_freeMetabelianProP_of_realize hA2
  have hGZ_proP : IsProP p (G ⧸ Subgroup.center G) :=
    (isProP_freeMetabelianProP p).of_equiv eGZ.symm
  have hZ_comm : Subgroup.center G ≤ commutator G := by
    rw [realize_gammaSentence_iff] at hGamma
    obtain ⟨x₀, y₀, hx₀y₀⟩ := hGamma
    intro z hz
    obtain ⟨n₁, _, n₂, _, rfl⟩ := hx₀y₀ z hz
    exact Subgroup.mul_mem _
      (commElem_mem_commutator (Subgroup.mem_top n₁) (Subgroup.mem_top x₀))
      (commElem_mem_commutator (Subgroup.mem_top n₂) (Subgroup.mem_top y₀))
  have hG_proP : IsProP p G :=
    isProP_of_quotient_center_isProP_and_center_le_commutator hGZ_proP hZ_comm
  rw [realize_twoGenRankSentence_iff] at hA1
  obtain ⟨x, y, hbasis_parts⟩ := hA1
  have hbasis :
      (let _ := TauCeti.Group.structureOfGroup G; (twoGenBasisFormula p).Realize ![x, y]) :=
    (realize_twoGenBasisFormula_iff p x y).mpr hbasis_parts
  have hgen : (Subgroup.closure ({x, y} : Set G)).topologicalClosure = ⊤ :=
    topologicalClosure_eq_top_of_realize_twoGenBasisFormula hG_proP hbasis
  let fPair : ULift (Fin 2) → G := fun k ↦ if k.down = 0 then x else y
  let θ : freeProPTwo p →ₜ* G := (freeProP.lift hG_proP fPair).comp
    ((freeProP.uliftEquiv p (Fin 2)).symm : freeProPTwo p →ₜ* freeProP p (ULift (Fin 2)))
  have hθX : θ (genX p) = x := by simp [θ, fPair, genX_def]
  have hθY : θ (genY p) = y := by simp [θ, fPair, genY_def]
  have hθ_u : θ (commU p) = commElem y x := by
    simp only [commU_def, commElem_def, map_mul, map_inv, hθX, hθY]
  have hθ_surj : Function.Surjective θ := by
    have hrange : Set.range fPair = {x, y} := by
      ext z
      simp only [Set.mem_range, ULift.exists, Fin.exists_fin_two, Set.mem_insert_iff,
        Set.mem_singleton_iff, fPair]
      exact ⟨by rintro (rfl | rfl) <;> simp, by rintro (rfl | rfl) <;> simp⟩
    have hdense : Dense ((Subgroup.closure (Set.range fPair) : Subgroup G) : Set G) := by
      rw [hrange, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, hgen, Subgroup.coe_top]
    exact (freeProP.lift_surjective hG_proP hdense).comp
      (freeProP.uliftEquiv p (Fin 2)).symm.surjective
  let K : Subgroup (freeProPTwo p) := θ.toMonoidHom.ker
  let _ : K.Normal := MonoidHom.normal_ker θ.toMonoidHom
  have hD_map : (derivedSubgroup p).map θ.toMonoidHom = commutator G := by
    have hcomm_coe : ((commutator G : Subgroup G) : Set G) = twoGenCommSet Set.univ x y := by
      have heq : commutator G = ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := rfl
      rw [heq, ← Subgroup.coe_top]
      exact twoGenCommSet_eq_commutator hG_proP hgen ⊤ isClosed_univ
    have hcomm_closed : IsClosed ((commutator G : Subgroup G) : Set G) := by
      rw [hcomm_coe]
      exact twoGenCommSet_isClosed_of_isClosed ⊤ isClosed_univ x y
    apply le_antisymm
    · rintro _ ⟨d, hd, rfl⟩
      have hle : derivedSubgroup p ≤ (commutator G).comap θ.toMonoidHom := by
        refine Subgroup.topologicalClosure_minimal _ ?_ (hcomm_closed.preimage θ.continuous)
        rw [Subgroup.commutator_le]
        intro a _ b _
        change θ ⁅a, b⁆ ∈ commutator G
        rw [map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact hle hd
    · intro z hz
      have hz' : z ∈ twoGenCommSet Set.univ x y := hcomm_coe ▸ hz
      obtain ⟨g₁, _, g₂, _, rfl⟩ := hz'
      obtain ⟨f₁, rfl⟩ := hθ_surj g₁
      obtain ⟨f₂, rfl⟩ := hθ_surj g₂
      refine ⟨commElem f₁ (genX p) * commElem f₂ (genY p), ?_, ?_⟩
      · rw [derivedSubgroup_eq_commutator_top]
        exact Subgroup.mul_mem _
          (commElem_mem_commutator (Subgroup.mem_top f₁) (Subgroup.mem_top (genX p)))
          (commElem_mem_commutator (Subgroup.mem_top f₂) (Subgroup.mem_top (genY p)))
      · change θ (commElem f₁ (genX p) * commElem f₂ (genY p)) =
          commElem (θ f₁) x * commElem (θ f₂) y
        simp only [map_mul, commElem_def, map_inv, hθX, hθY]
  let ψZ : G →ₜ* FreeMetabelianProP p :=
    { toMonoidHom := eGZ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center G))
      continuous_toFun := eGZ.continuous.comp QuotientGroup.continuous_mk }
  have hψZ_surj : Function.Surjective ψZ :=
    eGZ.surjective.comp (QuotientGroup.mk'_surjective (Subgroup.center G))
  have hψZ_ker : ψZ.toMonoidHom.ker = Subgroup.center G := by
    ext g
    rw [MonoidHom.mem_ker]
    change eGZ.toMulEquiv (g : G ⧸ Subgroup.center G) = 1 ↔ g ∈ Subgroup.center G
    rw [map_eq_one_iff eGZ.toMulEquiv eGZ.toMulEquiv.injective, QuotientGroup.eq_one_iff]
  have hD₂_map_le : (secondDerivedSubgroup p).map θ.toMonoidHom ≤ Subgroup.center G := by
    rw [← hψZ_ker, Subgroup.map_le_iff_le_comap]
    let φZ := ψZ.comp θ
    have hD_map_M : (derivedSubgroup p).map φZ.toMonoidHom ≤
        (derivedSubgroup p).map (QuotientGroup.mk' (secondDerivedSubgroup p)) := by
      have hM_cl : IsClosed (((derivedSubgroup p).map
          (QuotientGroup.mk' (secondDerivedSubgroup p)) : Subgroup (FreeMetabelianProP p)) :
          Set (FreeMetabelianProP p)) := by
        have _ : CompactSpace (derivedSubgroup p) :=
          isCompact_iff_compactSpace.mp (isClosed_derivedSubgroup p).isCompact
        have himg : ((derivedSubgroup p).map
            (QuotientGroup.mk' (secondDerivedSubgroup p)) : Set (FreeMetabelianProP p)) =
            Set.range (fun d : derivedSubgroup p ↦
              (QuotientGroup.mk' (secondDerivedSubgroup p)) (d : freeProPTwo p)) := by
          ext z; simp
        rw [himg]
        exact (isCompact_range (QuotientGroup.continuous_mk.comp continuous_subtype_val)).isClosed
      rw [Subgroup.map_le_iff_le_comap]
      refine Subgroup.topologicalClosure_minimal _ ?_ (hM_cl.preimage φZ.continuous)
      rw [Subgroup.commutator_le]
      intro a _ b _
      change φZ ⁅a, b⁆ ∈ (derivedSubgroup p).map (QuotientGroup.mk' (secondDerivedSubgroup p))
      obtain ⟨w₁, hw₁⟩ := QuotientGroup.mk'_surjective (secondDerivedSubgroup p) (φZ a)
      obtain ⟨w₂, hw₂⟩ := QuotientGroup.mk'_surjective (secondDerivedSubgroup p) (φZ b)
      rw [map_commutatorElement, ← hw₁, ← hw₂, ← map_commutatorElement]
      exact ⟨⁅w₁, w₂⁆, Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)), rfl⟩
    have hker_eq : (ψZ.toMonoidHom.ker).comap θ.toMonoidHom = φZ.toMonoidHom.ker := rfl
    rw [hker_eq]
    refine Subgroup.topologicalClosure_minimal _ ?_ φZ.isClosed_ker
    rw [Subgroup.commutator_le]
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨u₁, hu₁, hu₁eq⟩ := hD_map_M (Subgroup.mem_map_of_mem _ hd₁)
    obtain ⟨u₂, hu₂, hu₂eq⟩ := hD_map_M (Subgroup.mem_map_of_mem _ hd₂)
    rw [MonoidHom.mem_ker]
    change φZ.toMonoidHom ⁅d₁, d₂⁆ = 1
    rw [map_commutatorElement, ← hu₁eq, ← hu₂eq, ← map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hu₁ hu₂)
  have hD₂_le_ker : secondDerivedSubgroup p ≤ (ψZ.comp θ).toMonoidHom.ker := by
    intro d hd
    rw [MonoidHom.mem_ker]
    change θ d ∈ ψZ.toMonoidHom.ker
    rw [hψZ_ker]
    exact hD₂_map_le ⟨d, hd, rfl⟩
  let β : FreeMetabelianProP p →ₜ* FreeMetabelianProP p :=
    (ψZ.comp θ).quotientLift (secondDerivedSubgroup p) hD₂_le_ker
  have hβ_surj : Function.Surjective β := fun w ↦ by
    obtain ⟨f, rfl⟩ := (hψZ_surj.comp hθ_surj) w
    exact ⟨(f : FreeMetabelianProP p), ContinuousMonoidHom.quotientLift_mk _ _ hD₂_le_ker f⟩
  have hβ_inj : Function.Injective β := by
    have hgenM : (Subgroup.closure
        ({(QuotientGroup.mk' (secondDerivedSubgroup p)) (genX p),
          (QuotientGroup.mk' (secondDerivedSubgroup p)) (genY p)} :
          Set (FreeMetabelianProP p))).topologicalClosure = ⊤ :=
      topologicalClosure_pair_eq_top_of_surjective (topologicalClosure_closure_genX_genY p)
        (QuotientGroup.mk' (secondDerivedSubgroup p)) QuotientGroup.continuous_mk
        (QuotientGroup.mk'_surjective (secondDerivedSubgroup p))
    have htfgM : IsTopologicallyFinitelyGenerated (FreeMetabelianProP p) :=
      ((Set.finite_singleton _).insert _).isTopologicallyFinitelyGenerated hgenM
    exact htfgM.injective_of_surjective β.continuous hβ_surj
  have hK_le_D₂ : K ≤ secondDerivedSubgroup p := fun k hk ↦ by
    have hk' : θ k = 1 := hk
    have h1 : β (QuotientGroup.mk' (secondDerivedSubgroup p) k) = 1 := by
      rw [QuotientGroup.mk'_apply, ContinuousMonoidHom.quotientLift_mk]
      change ψZ (θ k) = 1
      rw [hk', map_one]
    exact (QuotientGroup.eq_one_iff k).mp (hβ_inj (h1.trans (map_one β).symm))
  have hD₂_map_eq : (secondDerivedSubgroup p).map θ.toMonoidHom = Subgroup.center G := by
    refine le_antisymm hD₂_map_le fun z hz ↦ ?_
    obtain ⟨f, rfl⟩ := hθ_surj z
    have h1 : β (QuotientGroup.mk' (secondDerivedSubgroup p) f) = 1 := by
      rw [QuotientGroup.mk'_apply, ContinuousMonoidHom.quotientLift_mk]
      change θ f ∈ ψZ.toMonoidHom.ker
      rwa [hψZ_ker]
    have hfD₂ : f ∈ secondDerivedSubgroup p :=
      (QuotientGroup.eq_one_iff f).mp (hβ_inj (h1.trans (map_one β).symm))
    exact ⟨f, hfD₂, rfl⟩
  have hQ_le_K : centerByMetabelianKernel p ≤ K := by
    refine Subgroup.topologicalClosure_minimal _ ?_ θ.isClosed_ker
    rw [Subgroup.commutator_le]
    intro d hd f _
    have hdZ : θ d ∈ Subgroup.center G := hD₂_map_le ⟨d, hd, rfl⟩
    change θ ⁅d, f⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact ((Subgroup.mem_center_iff.mp hdZ) (θ f)).symm
  have hK_eq_Q : K = centerByMetabelianKernel p := by
    refine le_antisymm ?_ hQ_le_K
    by_contra hnot
    obtain ⟨k₀, hk₀K, hk₀Q⟩ : ∃ k ∈ K, k ∉ centerByMetabelianKernel p :=
      Set.not_subset.mp hnot
    have hk₀_sq_not_Q : k₀ ^ 2 ∉ centerByMetabelianKernel p := by
      intro hk₀_sq_Q
      have hk₀D₂ : k₀ ∈ secondDerivedSubgroup p := hK_le_D₂ hk₀K
      have hk₀_sq_comm : k₀ ^ 2 ∈
          ⁅secondDerivedSubgroup p, (⊤ : Subgroup (freeProPTwo p))⁆ := by
        rwa [← centerByMetabelianKernel_eq_commutator p]
      let m₀ : Additive (QuotientD2D3 p) := Additive.ofMul (QuotientGroup.mk ⟨k₀, hk₀D₂⟩)
      have hm2 : (2 : ℤ_[p]) • m₀ =
          Additive.ofMul (QuotientGroup.mk ⟨k₀ ^ 2, (secondDerivedSubgroup p).pow_mem hk₀D₂ 2⟩ :
            QuotientD2D3 p) := by
        have hpow : (⟨k₀ ^ 2, (secondDerivedSubgroup p).pow_mem hk₀D₂ 2⟩ :
            secondDerivedSubgroup p) = ⟨k₀, hk₀D₂⟩ * ⟨k₀, hk₀D₂⟩ := Subtype.ext (sq k₀)
        rw [hpow, QuotientGroup.mk_mul, ofMul_mul, ← two_smul ℤ_[p] m₀]
      obtain ⟨c₁, c₂, hc⟩ := commutator_quotientD2D3_eq p (k₀ ^ 2) hk₀_sq_comm
      rw [← hm2] at hc
      exact hk₀Q (mem_Q_of_mem_span_xy hk₀D₂
        (prop_P1_v p (2 : ℤ_[p]) (by norm_num) m₀ ⟨c₁, c₂, hc⟩))
    let CK : Subgroup (freeProPTwo p) :=
      derivedSubgroup p ⊓ (Subgroup.centralizer {θ (commU p)}).comap θ.toMonoidHom
    have hmem_CK : ∀ d : freeProPTwo p,
        d ∈ CK ↔ d ∈ derivedSubgroup p ∧ commElem (commU p) d ∈ K := fun d ↦ by
      simp only [CK, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
        Set.mem_singleton_iff, forall_eq, MonoidHom.mem_ker, K]
      refine and_congr_right fun _ ↦ ?_
      change (θ (commU p) * θ d = θ d * θ (commU p)) ↔ θ (commElem (commU p) d) = 1
      rw [commElem_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact ⟨fun h ↦ by
        calc
          (θ (commU p))⁻¹ * (θ d)⁻¹ * θ (commU p) * θ d =
              (θ (commU p))⁻¹ * (θ d)⁻¹ * (θ (commU p) * θ d) := by simp [mul_assoc]
          _ = (θ (commU p))⁻¹ * (θ d)⁻¹ * (θ d * θ (commU p)) := by rw [h]
          _ = 1 := by group, fun h ↦ by
        calc
          θ (commU p) * θ d = θ d * θ (commU p) *
              ((θ (commU p))⁻¹ * (θ d)⁻¹ * θ (commU p) * θ d) := by group
          _ = θ d * θ (commU p) := by rw [h, mul_one]⟩
    have hC_le_CK : subgroupC p ≤ CK := fun d hdC ↦ by
      have hdD := subgroupC_le_derivedSubgroup p hdC
      rw [hmem_CK]
      exact ⟨hdD, hQ_le_K ((centralizer_commU_mod_Q_iff_subgroupC p hdD).mpr hdC)⟩
    have hk₀_decomp : ∃ d ∈ CK, ∃ q ∈ centerByMetabelianKernel p,
        k₀ = commElem d (commU p) * q := by
      have hk₀D₂ : k₀ ∈ secondDerivedSubgroup p := hK_le_D₂ hk₀K
      have hset : k₀ ∈ (secondDerivedSubgroup p : Set (freeProPTwo p)) := hk₀D₂
      rw [secondDerivedSubgroup_eq_comm_u_mul_Q p] at hset
      obtain ⟨d, hdD, q, hqQ, hkq⟩ := hset
      refine ⟨d, (hmem_CK d).mpr ⟨hdD, ?_⟩, q, hqQ, hkq⟩
      have hdu_eq : commElem d (commU p) = k₀ * q⁻¹ := by rw [hkq]; group
      rw [← commElem_inv_eq, hdu_eq]
      exact K.inv_mem (K.mul_mem hk₀K (K.inv_mem (hQ_le_K hqQ)))
    obtain ⟨d₀, hd₀CK, q₀, hq₀Q, hk₀_eq⟩ := hk₀_decomp
    have hd₀_sq_not_C : d₀ ^ 2 ∉ subgroupC p := by
      intro hd₀_sq_C
      have hd₀D : d₀ ∈ derivedSubgroup p := hd₀CK.1
      have hsq_comm : commElem (d₀ ^ 2) (commU p) ∈ centerByMetabelianKernel p := by
        rw [← inv_mem_iff, commElem_inv_eq]
        exact (centralizer_commU_mod_Q_iff_subgroupC p ((derivedSubgroup p).pow_mem hd₀D 2)).mpr
          hd₀_sq_C
      let qQ := QuotientGroup.mk' (centerByMetabelianKernel p)
      have huD : commU p ∈ derivedSubgroup p :=
        Subgroup.le_topologicalClosure _
          (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      have hduD₂ : commElem d₀ (commU p) ∈ secondDerivedSubgroup p :=
        Subgroup.le_topologicalClosure _ (commElem_mem_commutator hd₀D huD)
      have hcomm_ddu : commElem (commElem d₀ (commU p)) d₀ ∈ centerByMetabelianKernel p := by
        rw [centerByMetabelianKernel_def]
        exact Subgroup.le_topologicalClosure _ (commElem_mem_commutator hduD₂ (Subgroup.mem_top d₀))
      have hq1 : qQ (k₀ ^ 2) = 1 := by
        have hq0_1 : qQ q₀ = 1 := (QuotientGroup.eq_one_iff q₀).mpr hq₀Q
        have hcomm_1 : qQ (commElem (commElem d₀ (commU p)) d₀) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hcomm_ddu
        have hsq_1 : qQ (commElem (d₀ ^ 2) (commU p)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hsq_comm
        have hk₀q : qQ (k₀ ^ 2) = (qQ (commElem d₀ (commU p))) ^ 2 := by
          rw [sq, map_mul, hk₀_eq, map_mul, hq0_1, mul_one, sq]
        have hd₀q : qQ (commElem (d₀ ^ 2) (commU p)) = (qQ (commElem d₀ (commU p))) ^ 2 := by
          rw [sq, commElem_mul_left, map_mul, map_mul, hcomm_1, mul_one, ← sq]
        rw [hk₀q, ← hd₀q, hsq_1]
      exact hk₀_sq_not_Q ((QuotientGroup.eq_one_iff _).mp hq1)
    obtain ⟨c₀, hc₀C, a₀, ha₀N, hd₀_sq_eq⟩ := sq_mem_subgroupC_mul_subgroupN p hd₀CK.1
    have ha₀_CK : a₀ ∈ CK := by
      have ha₀_eq : a₀ = c₀⁻¹ * d₀ ^ 2 := by rw [hd₀_sq_eq]; group
      rw [ha₀_eq]
      exact CK.mul_mem (CK.inv_mem (hC_le_CK hc₀C)) (CK.pow_mem hd₀CK 2)
    have ha₀_not_D₂ : a₀ ∉ secondDerivedSubgroup p := fun ha₀D₂ ↦
      hd₀_sq_not_C
        (hd₀_sq_eq ▸ (subgroupC p).mul_mem hc₀C (secondDerivedSubgroup_le_subgroupC p ha₀D₂))
    have hcomm_coe : ((commutator G : Subgroup G) : Set G) = twoGenCommSet Set.univ x y := by
      have heq : commutator G = ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := rfl
      rw [heq, ← Subgroup.coe_top]
      exact twoGenCommSet_eq_commutator hG_proP hgen ⊤ isClosed_univ
    have hθa₀_comm : θ a₀ ∈ twoGenCommSet Set.univ x y := by
      rw [← hcomm_coe, SetLike.mem_coe, ← hD_map]
      exact ⟨a₀, ha₀_CK.1, rfl⟩
    have hθa₀_u : commElem y x * θ a₀ = θ a₀ * commElem y x := by
      rw [← hθ_u]
      have hcomm1 : θ (commElem (commU p) a₀) = 1 := ((hmem_CK a₀).mp ha₀_CK).2
      rw [commElem_def, map_mul, map_mul, map_mul, map_inv, map_inv] at hcomm1
      calc
        θ (commU p) * θ a₀ =
            θ a₀ * θ (commU p) * ((θ (commU p))⁻¹ * (θ a₀)⁻¹ * θ (commU p) * θ a₀) := by group
        _ = θ a₀ * θ (commU p) := by rw [hcomm1, mul_one]
    have hθa₀_not_Z : θ a₀ ∉ Subgroup.center G := fun hmemZ ↦ by
      rw [← hD₂_map_eq] at hmemZ
      obtain ⟨w, hwD₂, hwa⟩ := hmemZ
      have hwa' : θ w = θ a₀ := hwa
      have hker : w⁻¹ * a₀ ∈ K := by
        change θ (w⁻¹ * a₀) = 1
        rw [map_mul, map_inv, hwa', inv_mul_cancel]
      have ha₀D₂ : a₀ ∈ secondDerivedSubgroup p := by
        rw [show a₀ = w * (w⁻¹ * a₀) by group]
        exact (secondDerivedSubgroup p).mul_mem hwD₂ (hK_le_D₂ hker)
      exact ha₀_not_D₂ ha₀D₂
    rw [realize_axiomA4Sentence_iff] at hA4
    have hN_le_CK : subgroupN p ≤ CK := fun n hnN ↦ by
      have hnD := subgroupN_le_derivedSubgroup p hnN
      rw [hmem_CK]
      refine ⟨hnD, ?_⟩
      have hθn_comm : θ n ∈ twoGenCommSet Set.univ x y := by
        rw [← hcomm_coe, SetLike.mem_coe, ← hD_map]
        exact ⟨n, hnD, rfl⟩
      have hanQ : commElem a₀ n ∈ centerByMetabelianKernel p :=
        (centralizer_mod_Q_iff_subgroupN p ha₀N ha₀_not_D₂ hnD).mpr hnN
      have hanK : θ a₀ * θ n = θ n * θ a₀ := by
        have h1 : θ (commElem a₀ n) = 1 := hQ_le_K hanQ
        rw [commElem_def, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
        calc
          θ a₀ * θ n = θ n * θ a₀ * ((θ a₀)⁻¹ * (θ n)⁻¹ * θ a₀ * θ n) := by group
          _ = θ n * θ a₀ := by rw [h1, mul_one]
      have hun := (hA4 x y hbasis (θ a₀) hθa₀_comm hθa₀_u hθa₀_not_Z (θ n) hθn_comm).mp hanK
      change θ (commElem (commU p) n) = 1
      rw [commElem_def, map_mul, map_mul, map_mul, map_inv, map_inv, hθ_u]
      calc
        (commElem y x)⁻¹ * (θ n)⁻¹ * commElem y x * θ n =
            (commElem y x)⁻¹ * (θ n)⁻¹ * (commElem y x * θ n) := by simp [mul_assoc]
        _ = (commElem y x)⁻¹ * (θ n)⁻¹ * (θ n * commElem y x) := by rw [hun]
        _ = 1 := by group
    have hD_sq_CK : ∀ d ∈ derivedSubgroup p, d ^ 2 ∈ CK := fun d hd ↦ by
      obtain ⟨c, hcC, n, hnN, hdn⟩ := sq_mem_subgroupC_mul_subgroupN p hd
      rw [hdn]
      exact CK.mul_mem (hC_le_CK hcC) (hN_le_CK hnN)
    have hD₂_sq_K : ∀ w ∈ secondDerivedSubgroup p, w ^ 2 ∈ K := fun w hw ↦ by
      have hw_set : w ∈ (secondDerivedSubgroup p : Set (freeProPTwo p)) := hw
      rw [secondDerivedSubgroup_eq_comm_u_mul_Q p] at hw_set
      obtain ⟨d, hdD, q, hqQ, rfl⟩ := hw_set
      have hdu_K : commElem (d ^ 2) (commU p) ∈ K := by
        rw [← inv_mem_iff, commElem_inv_eq]
        exact ((hmem_CK (d ^ 2)).mp (hD_sq_CK d hdD)).2
      have hq_K : q ∈ K := hQ_le_K hqQ
      have huD : commU p ∈ derivedSubgroup p :=
        Subgroup.le_topologicalClosure _
          (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      have hduD₂ : commElem d (commU p) ∈ secondDerivedSubgroup p :=
        Subgroup.le_topologicalClosure _ (commElem_mem_commutator hdD huD)
      have hcomm_K : commElem (commElem d (commU p)) d ∈ K := by
        apply hQ_le_K
        rw [centerByMetabelianKernel_def]
        exact Subgroup.le_topologicalClosure _ (commElem_mem_commutator hduD₂ (Subgroup.mem_top d))
      let πK := QuotientGroup.mk' K
      apply (QuotientGroup.eq_one_iff _).mp
      change πK ((commElem d (commU p) * q) ^ 2) = 1
      have hq_1 : πK q = 1 := (QuotientGroup.eq_one_iff q).mpr hq_K
      have hcomm_1 : πK (commElem (commElem d (commU p)) d) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hcomm_K
      have hdu_1 : πK (commElem (d ^ 2) (commU p)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hdu_K
      calc
        πK ((commElem d (commU p) * q) ^ 2) = (πK (commElem d (commU p))) ^ 2 := by
          rw [sq, map_mul, map_mul, hq_1, mul_one, ← sq]
        _ = πK (commElem (d ^ 2) (commU p)) := by
          rw [sq]
          conv_rhs => rw [sq, commElem_mul_left, map_mul, map_mul, hcomm_1, mul_one]
        _ = 1 := hdu_1
    rw [realize_centerSqNeOneSentence_iff] at hA3
    obtain ⟨z, hzZ, hz_ne⟩ := hA3
    rw [← hD₂_map_eq] at hzZ
    obtain ⟨w, hwD₂, rfl⟩ := hzZ
    apply hz_ne
    rw [← map_mul, ← sq]
    exact hD₂_sq_K w hwD₂
  let θBar : FreeCentreByMetabelianProP p →ₜ* G :=
    θ.quotientLift (centerByMetabelianKernel p) hQ_le_K
  have hθBar_surj : Function.Surjective θBar := fun g ↦ by
    obtain ⟨w, rfl⟩ := hθ_surj g
    exact ⟨(w : FreeCentreByMetabelianProP p), ContinuousMonoidHom.quotientLift_mk θ _ hQ_le_K w⟩
  have hθBar_inj : Function.Injective θBar :=
    (MonoidHom.ker_eq_bot_iff (θBar : FreeCentreByMetabelianProP p →* G)).mp <|
      eq_bot_iff.mpr fun z hz ↦ by
        obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
        rw [MonoidHom.mem_ker] at hz
        change θBar (w : FreeCentreByMetabelianProP p) = 1 at hz
        rw [ContinuousMonoidHom.quotientLift_mk] at hz
        exact (QuotientGroup.eq_one_iff w).mpr (hK_eq_Q ▸ hz)
  let b := MulEquiv.ofBijective (θBar : FreeCentreByMetabelianProP p →* G) ⟨hθBar_inj, hθBar_surj⟩
  exact ⟨(b.toContinuousMulEquiv
    (fun _ ↦ (θBar.continuous.homeoOfEquivCompactToT2 (f := b.toEquiv)).isOpen_preimage)).symm⟩

/-- **First claim of Theorem `\ref{mainthm}` (`main.tex` lines 42–43)**:
`FreeCentreByMetabelianProP p` (`F/Q`) is finitely axiomatizable among all profinite groups. -/
theorem isFinitelyAxiomatizableAmongProfinite_freeCentreByMetabelianProP.{v} (p : ℕ)
    [Fact p.Prime] :
    IsFinitelyAxiomatizableAmongProfinite.{0, v} (FreeCentreByMetabelianProP p) := by
  have _ : CompactSpace (FreeCentreByMetabelianProP p) := Quotient.compactSpace
  refine ⟨inferInstance, inferInstance, inferInstance, centreByMetabelianFASentence p,
    realize_centreByMetabelianFASentence_freeCentreByMetabelianProP p, ?_⟩
  intro H _ _ _ _ _
  refine ⟨fun hH ↦ nonempty_continuousMulEquiv_freeCentreByMetabelianProP_of_realize hH, ?_⟩
  rintro ⟨e⟩
  exact (realize_sentence_of_mulEquiv e.toMulEquiv (centreByMetabelianFASentence p)).mpr
    (realize_centreByMetabelianFASentence_freeCentreByMetabelianProP p)

end CentreByMetabelianReverse

end Papers.arxiv_2505_04816
