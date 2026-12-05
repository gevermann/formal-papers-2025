module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.RefinedStructure
import Mathlib.Tactic.FinCases

/-!
# Case I: Downward Twists and Hostile Configurations

Formalization of Section 2.4 (`\label{sec:caseI}`, lines 655–776) of Erdős–Lippner–Nevo–Soukup
(`arXiv:2511.13564v1`), treating the Case I regime in which $R_N$ is an independent set:
iterated downward-twist hinge-flips on $R_0 \times R_N$, degree-sequence bounds showing
$D_m + 1^{-p}_{-q} \in \mathbb{D}(n, \Sigma, c_1, c_2)$ (Lemma 2.15), the partition
$(R_0^0, R_0^1)$ of $R_0$ with neighborhood completeness for $R_0^0$ (Lemma 2.16), the terminal
hostile configuration $(K \cup R_0^0, Y \cup R_N, R_0^1)$ (Lemma 2.17), and a concrete
`[Nontrivial]` non-vacuity witness on `Fin 8` executing a nontrivial downward twist.

## Main declarations

* `Papers.arxiv_2511_13564.caseOneR00`, `Papers.arxiv_2511_13564.caseOneR01`: the terminal
  partition `(R_0^0, R_0^1)` of `refinedR0 G p q`.
* `Papers.arxiv_2511_13564.IsDownwardTwistStep`,
  `Papers.arxiv_2511_13564.IsDownwardTwist`: single downward-twist step `(x, y) ⇒ (x, z)` and
  finite downward-twist sequences starting from `G`.
* `Papers.arxiv_2511_13564.caseOne_depressSeq_mem_simpleRegion`,
  `Papers.arxiv_2511_13564.caseOne_mem_realizations_perturbSeq_depressSeq`: Lemma 2.15.
* `Papers.arxiv_2511_13564.refinedR0_subset_neighborSet_of_mem_caseOneR00`: Lemma 2.16.
* `Papers.arxiv_2511_13564.isHostileConfiguration_caseOne_terminal`: Lemma 2.17.
* `Papers.arxiv_2511_13564.exists_caseOne_terminal_hostile`: terminal Case I theorem producing
  `D'' ∈ simpleRegion n σ c₁ c₂` and a hostile realization
  `G_m ∈ realizations (perturbSeq D'' p q)`.
* `Papers.arxiv_2511_13564.caseOne_downwardTwist_fin8_witness`: concrete `[Nontrivial]` witness
  on `Fin 8` where a downward twist executes and yields a hostile configuration.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`, lines 655–776):
* Downward-twist process (lines 658–662): `IsDownwardTwistStep`, `IsDownwardTwist`.
* Lemma 2.15 (`\label{lm:hinge1}`, lines 708–735): `caseOne_depressSeq_mem_simpleRegion`,
  `caseOne_mem_realizations_perturbSeq_depressSeq`.
* Partition `(R_0^0, R_0^1)` (line 738): `caseOneR00`, `caseOneR01`.
* Lemma 2.16 (`\label{lm:R00}`, lines 740–747): `refinedR0_subset_neighborSet_of_mem_caseOneR00`.
* Lemma 2.17 (`\label{lm:dream-I}`, lines 749–772): `isHostileConfiguration_caseOne_terminal`,
  `exists_caseOne_terminal_hostile`.

## Formalization Notes

None. (In `\label{lm:R00}` on line 741 of `p-stable-final.tex`, the conclusion is written
$R_0 \subseteq \Gamma_m(r)$, omitting the self-loop exclusion $z \ne r$ since simple graphs are
loopless and downward twists require $x_\ell \ne z_\ell$; formalized as
`((refinedR0 G p q).erase r : Set (Fin n)) ⊆ G_m.neighborSet r`. In `\label{lm:hinge1}`, line 726
omits the `- 1` term from $z_\ell \notin \Gamma_{G_m}(z_\ell) \cap R_0$, which is restored here to
guarantee the witness $d$ satisfies $d \ne v_j$.)
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Terminal partition of `R_0` and downward-twist steps -/

section CaseOneDefs

/-- The subset `R_0^0 = {r ∈ R_0 : ∃ y ∈ R_N, G_m.Adj r y}` of `refinedR0 G p q` consisting of
vertices having at least one neighbor in `refinedRN G p q` in `G_m`. -/
noncomputable def caseOneR00 {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q : Fin n) :
    Finset (Fin n) := by
  classical
  exact (refinedR0 G p q).filter fun r ↦ ∃ y ∈ refinedRN G p q, G_m.Adj r y

/-- Definitional equation for `caseOneR00` under classical decidability. -/
theorem caseOneR00_def {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q : Fin n) :
    caseOneR00 G_m G p q =
      @Finset.filter (Fin n) (fun r ↦ ∃ y ∈ refinedRN G p q, G_m.Adj r y)
        (Classical.decPred _) (refinedR0 G p q) := by
  classical ext r; simp [caseOneR00]

/-- Membership in `caseOneR00 G_m G p q`. -/
@[simp, grind =]
theorem mem_caseOneR00_iff {n : ℕ} {G_m G : SimpleGraph (Fin n)} {p q r : Fin n} :
    r ∈ caseOneR00 G_m G p q ↔
      r ∈ refinedR0 G p q ∧ ∃ y ∈ refinedRN G p q, G_m.Adj r y := by
  classical simp [caseOneR00]

/-- The complement `R_0^1 = R_0 \ R_0^0` of `caseOneR00 G_m G p q` in `refinedR0 G p q`. -/
noncomputable def caseOneR01 {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q : Fin n) :
    Finset (Fin n) :=
  refinedR0 G p q \ caseOneR00 G_m G p q

/-- Definitional equation for `caseOneR01`. -/
theorem caseOneR01_def {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q : Fin n) :
    caseOneR01 G_m G p q = refinedR0 G p q \ caseOneR00 G_m G p q := by rfl

/-- Membership in `caseOneR01 G_m G p q`. -/
@[simp, grind =]
theorem mem_caseOneR01_iff {n : ℕ} {G_m G : SimpleGraph (Fin n)} {p q r : Fin n} :
    r ∈ caseOneR01 G_m G p q ↔
      r ∈ refinedR0 G p q ∧ ∀ y ∈ refinedRN G p q, ¬ G_m.Adj r y := by
  simp only [caseOneR01, Finset.mem_sdiff, mem_caseOneR00_iff, not_and, not_exists]
  exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, h hr⟩, fun ⟨hr, h⟩ ↦ ⟨hr, fun _ ↦ h⟩⟩

/-- `caseOneR00 G_m G p q ⊆ refinedR0 G p q`. -/
theorem caseOneR00_subset_refinedR0 {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q : Fin n) :
    caseOneR00 G_m G p q ⊆ refinedR0 G p q :=
  fun _ h ↦ (mem_caseOneR00_iff.mp h).1

/-- `caseOneR01 G_m G p q ⊆ refinedR0 G p q`. -/
theorem caseOneR01_subset_refinedR0 {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q : Fin n) :
    caseOneR01 G_m G p q ⊆ refinedR0 G p q :=
  fun _ h ↦ (mem_caseOneR01_iff.mp h).1

/-- `caseOneR00 G_m G p q` and `caseOneR01 G_m G p q` are disjoint. -/
theorem disjoint_caseOneR00_caseOneR01 {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q : Fin n) :
    Disjoint (caseOneR00 G_m G p q) (caseOneR01 G_m G p q) :=
  Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
    obtain ⟨_, y, hy, hadj⟩ := mem_caseOneR00_iff.mp h0
    exact (mem_caseOneR01_iff.mp h1).2 y hy hadj

/-- Partition `refinedR0 G p q = caseOneR00 G_m G p q ∪ caseOneR01 G_m G p q`. -/
theorem caseOneR00_union_caseOneR01 {n : ℕ} (G_m G : SimpleGraph (Fin n)) (p q : Fin n) :
    caseOneR00 G_m G p q ∪ caseOneR01 G_m G p q = refinedR0 G p q :=
  Finset.union_sdiff_of_subset (caseOneR00_subset_refinedR0 G_m G p q)

/-- A single downward-twist hinge-flip `(x, y) ⇒ (x, z)` from `G'` to `G''`, where
`x ≠ z ∈ refinedR0 G p q`, `y ∈ refinedRN G p q`, `G'.Adj x y`, and `¬ G'.Adj x z`. -/
def IsDownwardTwistStep {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n)
    (G' G'' : SimpleGraph (Fin n)) : Prop :=
  ∃ x ∈ refinedR0 G p q, ∃ z ∈ refinedR0 G p q, ∃ y ∈ refinedRN G p q,
    x ≠ z ∧ G'.Adj x y ∧ ¬ G'.Adj x z ∧ G'' = hingeFlip G' x y z

/-- Definitional equation for `IsDownwardTwistStep`. -/
theorem isDownwardTwistStep_def {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n)
    (G' G'' : SimpleGraph (Fin n)) :
    IsDownwardTwistStep G p q G' G'' =
      (∃ x ∈ refinedR0 G p q, ∃ z ∈ refinedR0 G p q, ∃ y ∈ refinedRN G p q,
        x ≠ z ∧ G'.Adj x y ∧ ¬ G'.Adj x z ∧ G'' = hingeFlip G' x y z) := by rfl

/-- Characterization of `IsDownwardTwistStep`. -/
@[simp, grind =]
theorem isDownwardTwistStep_iff {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n)
    (G' G'' : SimpleGraph (Fin n)) :
    IsDownwardTwistStep G p q G' G'' ↔
      ∃ x ∈ refinedR0 G p q, ∃ z ∈ refinedR0 G p q, ∃ y ∈ refinedRN G p q,
        x ≠ z ∧ G'.Adj x y ∧ ¬ G'.Adj x z ∧ G'' = hingeFlip G' x y z := by rfl

/-- `G_m` is reachable from `G` by a finite sequence of downward twists relative to `(p, q)`. -/
inductive IsDownwardTwist {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    SimpleGraph (Fin n) → Prop
  /-- Zero-step base case: `G` is reachable from itself. -/
  | refl : IsDownwardTwist G p q G
  /-- One-step extension along a valid downward-twist step. -/
  | step {G' G'' : SimpleGraph (Fin n)} :
      IsDownwardTwist G p q G' → IsDownwardTwistStep G p q G' G'' → IsDownwardTwist G p q G''

private lemma isDownwardTwist_adj_outside_R0 {n : ℕ} {G G_m : SimpleGraph (Fin n)} {p q : Fin n}
    (hm : IsDownwardTwist G p q G_m) :
    ∀ u v, u ∉ refinedR0 G p q → v ∉ refinedR0 G p q → (G_m.Adj u v ↔ G.Adj u v) := by
  induction hm with
  | refl => exact fun _ _ _ _ ↦ Iff.rfl
  | step _ hstep ih =>
    obtain ⟨x, hx, z, _, y, _, hxz, _, _, rfl⟩ := hstep
    intro u v hu hv
    rw [hingeFlip_adj_of_ne _ hxz]
    have h1 : s(u, v) ≠ s(x, y) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
    have h2 : s(u, v) ≠ s(x, z) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
    simpa [h1, h2] using ih u v hu hv

private lemma isDownwardTwist_adj_outside_R {n : ℕ} {G G_m : SimpleGraph (Fin n)} {p q : Fin n}
    (hm : IsDownwardTwist G p q G_m) :
    ∀ u v, u ∉ jmsR G p q ∨ v ∉ jmsR G p q → (G_m.Adj u v ↔ G.Adj u v) := by
  induction hm with
  | refl => exact fun _ _ _ ↦ Iff.rfl
  | step _ hstep ih =>
    obtain ⟨x, hx, z, hz, y, hy, hxz, _, _, rfl⟩ := hstep
    have hxR := refinedR0_subset_jmsR G p q hx
    have hzR := refinedR0_subset_jmsR G p q hz
    have hyR := refinedRN_subset_jmsR G p q hy
    intro u v huv
    rw [hingeFlip_adj_of_ne _ hxz]
    have h1 : s(u, v) ≠ s(x, y) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv with h | h <;>
        contradiction
    have h2 : s(u, v) ≠ s(x, z) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv with h | h <;>
        contradiction
    simpa [h1, h2] using ih u v huv

end CaseOneDefs

/-! ### Downward-twist invariants and degree bounds -/

section CaseOneInvariants

private lemma ne_of_disj {α : Type*} {A B : Finset α} (h : Disjoint A B) {a b : α}
    (ha : a ∈ A) (hb : b ∈ B) : a ≠ b :=
  fun hab ↦ Finset.disjoint_left.mp h ha (hab ▸ hb)

private lemma sym2_ne_of_adj_of_not_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : ¬ G.Adj c d) : s(a, b) ≠ s(c, d) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hcd hab; exact hcd hab.symm]

private structure CaseOneInv {n : ℕ} (c₁ c₂ : ℕ) (G : SimpleGraph (Fin n))
    (p q : Fin n) (G' : SimpleGraph (Fin n)) : Prop where
  adj_outside_R0 : ∀ u v, u ∉ refinedR0 G p q → v ∉ refinedR0 G p q →
    (G'.Adj u v ↔ G.Adj u v)
  adj_outside_R : ∀ u v, u ∉ jmsR G p q ∨ v ∉ jmsR G p q → (G'.Adj u v ↔ G.Adj u v)
  adj_R0_RN : ∀ x ∈ refinedR0 G p q, ∀ y ∈ refinedRN G p q, G'.Adj x y → G.Adj x y
  not_adj_R0 : ∀ x ∈ refinedR0 G p q, ∀ z ∈ refinedR0 G p q, ¬ G'.Adj x z → ¬ G.Adj x z
  sum_ncard : ∑ v : Fin n, (G'.neighborSet v).ncard = ∑ v : Fin n, (G.neighborSet v).ncard
  ncard_mem_R_bounds : ∀ v ∈ jmsR G p q,
    c₂ ≤ (G'.neighborSet v).ncard ∧ (G'.neighborSet v).ncard ≤ c₁

private lemma caseOneInv_neighborSet_eq_of_notMem_R {n c₁ c₂ : ℕ} {G : SimpleGraph (Fin n)}
    {p q : Fin n} {G' : SimpleGraph (Fin n)} (hinv : CaseOneInv c₁ c₂ G p q G')
    {v : Fin n} (hv : v ∉ jmsR G p q) :
    G'.neighborSet v = G.neighborSet v := by
  ext w; exact hinv.adj_outside_R v w (Or.inl hv)

private lemma caseOneInv_base {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q)) :
    CaseOneInv c₁ c₂ G p q G := by
  have hSR := (jms_disjoint_jmsR_and_union_eq_univ G p q).1
  refine ⟨fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ _ _ _ h ↦ h,
    fun _ _ _ _ h ↦ h, rfl, fun v hvR ↦ ?_⟩
  have hvp : v ≠ p := fun h ↦ Finset.disjoint_right.mp hSR hvR (by simp [h])
  have hvq : v ≠ q := fun h ↦ Finset.disjoint_right.mp hSR hvR (by simp [h])
  rw [mem_realizations_iff.mp hG v, perturbSeq_apply_of_ne D hvp hvq]
  exact (mem_simpleRegion_iff.mp hD).2.1 v

private lemma sum_ncard_hingeFlip {n : ℕ} (G' : SimpleGraph (Fin n)) {x y z : Fin n}
    (hyz : y ≠ z) (hxz : x ≠ z) (hxy : G'.Adj x y) (hnxz : ¬ G'.Adj x z) :
    ∑ v : Fin n, ((hingeFlip G' x y z).neighborSet v).ncard =
      ∑ v : Fin n, (G'.neighborSet v).ncard := by
  classical
  let f : Fin n → ℕ := fun v ↦ (G'.neighborSet v).ncard
  let g : Fin n → ℕ := fun v ↦ ((hingeFlip G' x y z).neighborSet v).ncard
  obtain ⟨hy, hz, hrest⟩ := hingeFlip_ncard_neighborSet G' hyz hxz hxy hnxz
  have hpos : 0 < f y := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxy.symm⟩
  have hsum_f := Finset.add_sum_erase Finset.univ f (Finset.mem_univ y)
  have hz_mem : z ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_univ z⟩
  have hsum_f' := Finset.add_sum_erase (Finset.univ.erase y) f hz_mem
  have hsum_g := Finset.add_sum_erase Finset.univ g (Finset.mem_univ y)
  have hsum_g' := Finset.add_sum_erase (Finset.univ.erase y) g hz_mem
  have hrest_eq : ∑ v ∈ (Finset.univ.erase y).erase z, g v =
      ∑ v ∈ (Finset.univ.erase y).erase z, f v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hv
    exact hrest v hv.2.1 hv.1
  change ∑ v : Fin n, g v = ∑ v : Fin n, f v
  rw [← hsum_g, ← hsum_g', ← hsum_f, ← hsum_f', hrest_eq]
  have hy' : g y = f y - 1 := hy
  have hz' : g z = f z + 1 := hz
  omega

private lemma ncard_ge_c2_of_adj_outside_R {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G G' : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hout : ∀ u v, u ∉ jmsR G p q ∨ v ∉ jmsR G p q → (G'.Adj u v ↔ G.Adj u v))
    {v : Fin n} (hvR : v ∈ jmsR G p q) :
    1 ≤ (G'.neighborSet v).ncard ∧ c₂ ≤ (G'.neighborSet v).ncard := by
  have hXR := (jms_disjoint_jmsR_and_union_eq_univ G p q).2.1
  have hsub : (↑(jmsX G p ∩ jmsX G v) : Set (Fin n)) ⊆ G'.neighborSet v := fun w hw ↦ by
    rw [Finset.mem_coe, Finset.mem_inter] at hw
    have hw_notR : w ∉ jmsR G p q := Finset.disjoint_left.mp hXR hw.1
    exact (hout v w (Or.inr hw_notR)).mpr (mem_jmsX_iff.mp hw.2)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  have hinter := Finset.card_inter_add_card_sdiff (jmsX G p) (jmsX G v)
  have hsdiff := card_sdiff_jmsX_le_one_of_mem_jmsR hvR
  obtain ⟨hc2, h2⟩ := card_jmsX_ge hD hG
  omega

private lemma preWitnessTrail_caseOne_six {n : ℕ} {G : SimpleGraph (Fin n)}
    {p q vⱼ vᵢ d z x y : Fin n} (hKR : Disjoint (jmsK G p) (jmsR G p q))
    (hvⱼK : vⱼ ∈ jmsK G p) (hvᵢK : vᵢ ∈ jmsK G p) (hv_ne : vⱼ ≠ vᵢ)
    (hx : x ∈ refinedR0 G p q) (hz : z ∈ refinedR0 G p q)
    (hy : y ∈ refinedRN G p q) (hdN : d ∈ refinedRN G p q)
    (hdvj : d ≠ vⱼ) (hn_vjd : ¬ G.Adj vⱼ d) (hdz : G.Adj z d)
    (hxz : x ≠ z) (hn_zx : ¬ G.Adj z x) (hG_xy : G.Adj x y) (hn_yvi : ¬ G.Adj y vᵢ) :
    IsPreWitnessTrail G vⱼ vᵢ [vⱼ, d, z, x, y, vᵢ] := by
  have h0N := disjoint_refinedR0_refinedRN G p q
  have hxR := refinedR0_subset_jmsR G p q hx
  have hzR := refinedR0_subset_jmsR G p q hz
  have hyR := refinedRN_subset_jmsR G p q hy
  rw [isPreWitnessTrail_iff]
  refine ⟨?_, rfl, rfl, ⟨2, rfl⟩, by simp⟩
  rw [isAltTrail_iff]
  refine ⟨by simp, fun k pr hk ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | _ | _ | k
    · obtain rfl : (vⱼ, d) = pr := Option.some.inj hk; exact ⟨hdvj.symm, by simp [hn_vjd]⟩
    · obtain rfl : (d, z) = pr := Option.some.inj hk; exact ⟨hdz.ne.symm, by simp [hdz.symm]⟩
    · obtain rfl : (z, x) = pr := Option.some.inj hk; exact ⟨hxz.symm, by simp [hn_zx]⟩
    · obtain rfl : (x, y) = pr := Option.some.inj hk; exact ⟨hG_xy.ne, by simp [hG_xy]⟩
    · obtain rfl : (y, vᵢ) = pr := Option.some.inj hk
      exact ⟨ne_of_disj hKR.symm hyR hvᵢK, by simp [hn_yvi]⟩
    · simp at hk
  · have he01 := sym2_ne_of_adj_of_not_adj hdz.symm hn_vjd
    have he02 : s(vⱼ, d) ≠ s(z, x) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ne_of_disj hKR hvⱼK hzR h1
      · exact ne_of_disj hKR hvⱼK hxR h1
    have he03 := sym2_ne_of_adj_of_not_adj hG_xy hn_vjd
    have he04 : s(vⱼ, d) ≠ s(y, vᵢ) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ne_of_disj hKR hvⱼK hyR h1
      · exact hv_ne h1
    have he12 := sym2_ne_of_adj_of_not_adj hdz.symm hn_zx
    have he13 : s(d, z) ≠ s(x, y) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ne_of_disj h0N hx hdN h1.symm
      · exact hxz h2.symm
    have he14 := sym2_ne_of_adj_of_not_adj hdz.symm hn_yvi
    have he23 := sym2_ne_of_adj_of_not_adj hG_xy hn_zx
    have he24 : s(z, x) ≠ s(y, vᵢ) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact ne_of_disj hKR hvᵢK hxR h2.symm
      · exact ne_of_disj h0N hx hy h2
    have he34 := sym2_ne_of_adj_of_not_adj hG_xy hn_yvi
    simp [he01.symm, he02, he03.symm, he04, he12, he13, he14, he23.symm, he24, he34]

private lemma caseOneInv_hingeFlip_R0_upper {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G G' : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs)
    (hinv : CaseOneInv c₁ c₂ G p q G') {x z y : Fin n}
    (hx : x ∈ refinedR0 G p q) (hz : z ∈ refinedR0 G p q) (hy : y ∈ refinedRN G p q)
    (hxz : x ≠ z) (hxy : G'.Adj x y) (hnxz : ¬ G'.Adj x z) :
    ((hingeFlip G' x y z).neighborSet z).ncard ≤ c₁ := by
  classical
  by_contra hgt
  have hc1_lt : c₁ < ((hingeFlip G' x y z).neighborSet z).ncard := by omega
  have hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs :=
    fun ⟨vs, hvs⟩ ↦ hno11 ⟨vs, hvs.mono (by decide)⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hKR, huniv, _, _, hK_clique, _, _⟩ :=
    jms_initial_structure hnb hno7
  have ⟨hSX, _⟩ := disjoint_jmsS_jmsX_and_jmsY hnb
  have hy_notK : ¬ jmsK G p ⊆ jmsX G y := (mem_refinedRN_iff.mp hy).2
  obtain ⟨vᵢ, hvᵢ_sdiff⟩ := Finset.sdiff_nonempty.mpr hy_notK
  rw [Finset.mem_sdiff] at hvᵢ_sdiff
  have hvᵢK : vᵢ ∈ jmsK G p := hvᵢ_sdiff.1
  have hn_yvi : ¬ G.Adj y vᵢ := fun h ↦ hvᵢ_sdiff.2 (mem_jmsX_iff.mpr h)
  have hyR : y ∈ jmsR G p q := refinedRN_subset_jmsR G p q hy
  have hsdiff_y := card_sdiff_jmsX_le_one_of_mem_jmsR hyR
  have hX_ge2 := (card_jmsX_ge hD hG).2
  have hinter_y := Finset.card_inter_add_card_sdiff (jmsX G p) (jmsX G y)
  obtain ⟨vⱼ, hvⱼ_inter⟩ := Finset.card_pos.mp (by omega : 0 < (jmsX G p ∩ jmsX G y).card)
  rw [Finset.mem_inter] at hvⱼ_inter
  have hvⱼX : vⱼ ∈ jmsX G p := hvⱼ_inter.1
  have hvⱼK : vⱼ ∈ jmsK G p := mem_jmsK_iff.mpr (Or.inl hvⱼX)
  have h_yvj : G.Adj y vⱼ := mem_jmsX_iff.mp hvⱼ_inter.2
  have hv_ne : vⱼ ≠ vᵢ := fun h ↦ hn_yvi (h ▸ h_yvj)
  have hvⱼp : vⱼ ≠ p := ne_of_disj hSX.symm hvⱼX (mem_jmsS_iff.mpr (Or.inl rfl))
  have hvⱼq : vⱼ ≠ q := ne_of_disj hSX.symm hvⱼX (mem_jmsS_iff.mpr (Or.inr rfl))
  have hdeg_vj : (G.neighborSet vⱼ).ncard ≤ c₁ := by
    rw [mem_realizations_iff.mp hG vⱼ, perturbSeq_apply_of_ne D hvⱼp hvⱼq]
    exact (mem_simpleRegion_iff.mp hD).2.1 vⱼ |>.2
  set R₀ := refinedR0 G p q
  set G'' := hingeFlip G' x y z
  let N''z : Finset (Fin n) := Finset.univ.filter (G''.Adj z ·)
  let Nz : Finset (Fin n) := Finset.univ.filter (G.Adj z ·)
  let Nv : Finset (Fin n) := Finset.univ.filter (G.Adj vⱼ ·)
  have hN''z_card : N''z.card = (G''.neighborSet z).ncard := by
    rw [← Set.ncard_coe_finset, show (N''z : Set _) = G''.neighborSet z by ext; simp [N''z]]
  have hNv_card : Nv.card = (G.neighborSet vⱼ).ncard := by
    rw [← Set.ncard_coe_finset, show (Nv : Set _) = G.neighborSet vⱼ by ext; simp [Nv]]
  have hsub_R0 : N''z ∩ R₀ ⊆ R₀.erase z := fun w hw ↦ by
    rw [Finset.mem_inter, Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨(G''.ne_of_adj hw.1.2).symm, hw.2⟩
  have hcard_R0 : (N''z ∩ R₀).card ≤ R₀.card - 1 := by
    have hle := Finset.card_le_card hsub_R0; rwa [Finset.card_erase_of_mem hz] at hle
  have hsub_off : N''z \ R₀ ⊆ Nz \ R₀ := fun w hw ↦ by
    rw [Finset.mem_sdiff, Finset.mem_filter] at hw
    have hw_not0 : w ∉ R₀ := hw.2
    have hne_xz : s(z, w) ≠ s(x, z) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨hzx, _⟩ | ⟨_, hwx⟩
      · exact hxz hzx.symm
      · exact hw_not0 (hwx ▸ hx)
    have hadj' : G'.Adj z w := by
      rcases (hingeFlip_adj_of_ne G' hxz z w).mp hw.1.2 with ⟨h', _⟩ | h_eq
      · exact h'
      · exact False.elim (hne_xz h_eq)
    have hadjG : G.Adj z w := by
      by_cases hwN : w ∈ refinedRN G p q
      · exact hinv.adj_R0_RN z hz w hwN hadj'
      · have hw_notR : w ∉ jmsR G p q := by
          rw [jmsR_eq_refinedR0_union_refinedRN, Finset.mem_union]
          exact fun h ↦ h.elim hw_not0 hwN
        exact (hinv.adj_outside_R z w (Or.inr hw_notR)).mp hadj'
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadjG⟩, hw_not0⟩
  have hcard_off : (N''z \ R₀).card ≤ (Nz \ R₀).card := Finset.card_le_card hsub_off
  have hR0_le_Nv : R₀.card ≤ (Nv ∩ R₀).card := Finset.card_le_card fun r hr ↦
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      (mem_jmsX_iff.mp ((mem_refinedR0_iff.mp hr).2 hvⱼK)).symm⟩, hr⟩
  have hvⱼ_mem_off : vⱼ ∈ Nz \ R₀ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ vⱼ, mem_jmsX_iff.mp ((mem_refinedR0_iff.mp hz).2 hvⱼK)⟩,
      fun h0 ↦ Finset.disjoint_left.mp hKR hvⱼK (refinedR0_subset_jmsR G p q h0)⟩
  have hR0_pos : 1 ≤ R₀.card := Finset.card_pos.mpr ⟨z, hz⟩
  have hsplit_N'' := Finset.card_inter_add_card_sdiff N''z R₀
  have hsplit_Nv := Finset.card_inter_add_card_sdiff Nv R₀
  rw [hN''z_card] at hsplit_N''; rw [hNv_card] at hsplit_Nv
  have herase_vj := Finset.card_erase_add_one hvⱼ_mem_off
  have hlt_diff : (Nv \ R₀).card < ((Nz \ R₀).erase vⱼ).card := by omega
  obtain ⟨d, hd_erase, hd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_diff
  rw [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter] at hd_erase
  have hdvj : d ≠ vⱼ := hd_erase.1
  have hdz : G.Adj z d := hd_erase.2.1.2
  have hd_not0 : d ∉ R₀ := hd_erase.2.2
  have hn_vjd : ¬ G.Adj vⱼ d := fun h ↦
    hd_not (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩, hd_not0⟩)
  have hzR : z ∈ jmsR G p q := refinedR0_subset_jmsR G p q hz
  have hdR : d ∈ jmsR G p q := by
    have huniv_d : d ∈ jmsS p q ∪ jmsK G p ∪ jmsY G p ∪ jmsR G p q := huniv ▸ Finset.mem_univ d
    simp only [Finset.mem_union] at huniv_d
    rcases huniv_d with ((hdS | hdK) | hdY) | hdR
    · have hzX : z ∈ jmsX G p := mem_jmsX_of_adj_or_adj hnb
        ((mem_jmsS_iff.mp hdS).elim (fun hp ↦ Or.inl (hp ▸ hdz.symm))
          (fun hq ↦ Or.inr (hq ▸ hdz.symm)))
      exact False.elim (Finset.disjoint_right.mp (jms_disjoint_jmsR_and_union_eq_univ G p q).2.1
        hzR hzX)
    · exact False.elim (hn_vjd (hK_clique hvⱼK hdK hdvj.symm))
    · exact False.elim (jms_not_adj_of_mem_jmsY_of_mem_jmsR hdY hzR hdz.symm)
    · exact hdR
  have hdN : d ∈ refinedRN G p q := mem_refinedRN_iff.mpr ⟨hdR, fun hsub ↦ hd_not0
    (mem_refinedR0_iff.mpr ⟨hdR, hsub⟩)⟩
  have htr := preWitnessTrail_caseOne_six hKR hvⱼK hvᵢK hv_ne hx hz hy hdN hdvj hn_vjd hdz
    hxz (fun h ↦ hinv.not_adj_R0 x hx z hz hnxz h.symm) (hinv.adj_R0_RN x hx y hy hxy) hn_yvi
  refine no_preWitnessTrail_between_jmsK hnb hno11 hvⱼK hvᵢK hv_ne htr fun w hw ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hvⱼK, hvᵢK, refinedRN_subset_jmsR G p q hdN, hzR, refinedR0_subset_jmsR G p q hx, hyR]

private lemma caseOneInv_step {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G G' G'' : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs)
    (hinv : CaseOneInv c₁ c₂ G p q G') (hstep : IsDownwardTwistStep G p q G' G'') :
    CaseOneInv c₁ c₂ G p q G'' := by
  obtain ⟨x, hx, z, hz, y, hy, hxz, hxy, hnxz, rfl⟩ := hstep
  have hyz : y ≠ z := ne_of_disj (disjoint_refinedR0_refinedRN G p q).symm hy hz
  have hxR : x ∈ jmsR G p q := refinedR0_subset_jmsR G p q hx
  have hzR : z ∈ jmsR G p q := refinedR0_subset_jmsR G p q hz
  have hyR : y ∈ jmsR G p q := refinedRN_subset_jmsR G p q hy
  have hout_R0 : ∀ u v, u ∉ refinedR0 G p q → v ∉ refinedR0 G p q →
      ((hingeFlip G' x y z).Adj u v ↔ G.Adj u v) := fun u v hu hv ↦ by
    rw [hingeFlip_adj_of_ne G' hxz]
    have h1 : s(u, v) ≠ s(x, y) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact absurd hx (by assumption)
    have h2 : s(u, v) ≠ s(x, z) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact absurd hx (by assumption)
    simpa [h1, h2] using hinv.adj_outside_R0 u v hu hv
  have hout_R : ∀ u v, u ∉ jmsR G p q ∨ v ∉ jmsR G p q →
      ((hingeFlip G' x y z).Adj u v ↔ G.Adj u v) := fun u v huv ↦ by
    rw [hingeFlip_adj_of_ne G' hxz]
    have h1 : s(u, v) ≠ s(x, y) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv with h | h <;>
        contradiction
    have h2 : s(u, v) ≠ s(x, z) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv with h | h <;>
        contradiction
    simpa [h1, h2] using hinv.adj_outside_R u v huv
  refine ⟨hout_R0, hout_R, fun x' hx' y' hy' h' ↦ ?_, fun x' hx' z' hz' hn' ↦ ?_, ?_,
    fun v hvR ↦ ?_⟩
  · have hne : s(x', y') ≠ s(x, z) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨_, h⟩
      · exact ne_of_disj (disjoint_refinedR0_refinedRN G p q) hz hy' h.symm
      · exact ne_of_disj (disjoint_refinedR0_refinedRN G p q) hx hy' h.symm
    rcases (hingeFlip_adj_of_ne G' hxz x' y').mp h' with ⟨hG', _⟩ | h_eq
    · exact hinv.adj_R0_RN x' hx' y' hy' hG'
    · exact False.elim (hne h_eq)
  · have hne : s(x', z') ≠ s(x, y) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact ne_of_disj (disjoint_refinedR0_refinedRN G p q) hz' hy h
      · exact ne_of_disj (disjoint_refinedR0_refinedRN G p q) hx' hy h
    have hnG' : ¬ G'.Adj x' z' := fun hG' ↦
      hn' ((hingeFlip_adj_of_ne G' hxz x' z').mpr (Or.inl ⟨hG', hne⟩))
    exact hinv.not_adj_R0 x' hx' z' hz' hnG'
  · exact (sum_ncard_hingeFlip G' hyz hxz hxy hnxz).trans hinv.sum_ncard
  · obtain ⟨_, hc2_v⟩ := ncard_ge_c2_of_adj_outside_R hD hG hout_R hvR
    refine ⟨hc2_v, ?_⟩
    obtain ⟨hy_deg, hz_deg, hrest_deg⟩ := hingeFlip_ncard_neighborSet G' hyz hxz hxy hnxz
    by_cases hvy : v = y
    · subst hvy; rw [hy_deg]; have := (hinv.ncard_mem_R_bounds v hyR).2; omega
    · by_cases hvz : v = z
      · subst hvz; exact caseOneInv_hingeFlip_R0_upper hD hG hnb hno11 hinv hx hz hy hxz hxy hnxz
      · rw [hrest_deg v hvy hvz]; exact (hinv.ncard_mem_R_bounds v hvR).2

private lemma caseOneInv_of_isDownwardTwist {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G G_m : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs)
    (hm : IsDownwardTwist G p q G_m) :
    CaseOneInv c₁ c₂ G p q G_m := by
  induction hm with
  | refl => exact caseOneInv_base hD hG
  | step _ hstep ih => exact caseOneInv_step hD hG hnb hno11 ih hstep

private lemma caseOneInv_depressSeq_endpts {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G G_m : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hinv : CaseOneInv c₁ c₂ G p q G_m) :
    p ∉ jmsR G p q ∧ q ∉ jmsR G p q ∧
      (∀ v, v ∉ jmsR G p q → (G_m.neighborSet v).ncard = perturbSeq D p q v) ∧
      1 ≤ (G_m.neighborSet p).ncard ∧ 1 ≤ (G_m.neighborSet q).ncard ∧
      (p = q → 2 ≤ (G_m.neighborSet p).ncard) := by
  have hSR := (jms_disjoint_jmsR_and_union_eq_univ G p q).1
  have hD'_notR : ∀ v, v ∉ jmsR G p q → (G_m.neighborSet v).ncard = perturbSeq D p q v :=
    fun v hv ↦ by rw [caseOneInv_neighborSet_eq_of_notMem_R hinv hv, mem_realizations_iff.mp hG v]
  have hp_notR : p ∉ jmsR G p q := Finset.disjoint_left.mp hSR (mem_jmsS_iff.mpr (Or.inl rfl))
  have hq_notR : q ∉ jmsR G p q := Finset.disjoint_left.mp hSR (mem_jmsS_iff.mpr (Or.inr rfl))
  have hD_deg := (mem_simpleRegion_iff.mp hD).1
  refine ⟨hp_notR, hq_notR, hD'_notR, ?_, ?_, fun hpq ↦ ?_⟩
  · have := hD_deg.pos p; rw [hD'_notR p hp_notR, perturbSeq_apply]; omega
  · have := hD_deg.pos q; rw [hD'_notR q hq_notR, perturbSeq_apply]; omega
  · subst hpq; have := hD_deg.pos p; rw [hD'_notR p hp_notR, perturbSeq_apply_self]; omega

/-- Degree-sequence preservation along any downward-twist sequence starting from `G`:
`depressSeq (fun v ↦ (G_m.neighborSet v).ncard) p q ∈ simpleRegion n σ c₁ c₂`. -/
theorem caseOne_depressSeq_mem_simpleRegion {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G G_m : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs)
    (hm : IsDownwardTwist G p q G_m) :
    depressSeq (fun v ↦ (G_m.neighborSet v).ncard) p q ∈ simpleRegion n σ c₁ c₂ := by
  have hinv := caseOneInv_of_isDownwardTwist hD hG hnb hno11 hm
  obtain ⟨hp_notR, hq_notR, hD'_notR, hp1, hq1, hpq2⟩ :=
    caseOneInv_depressSeq_endpts hD hG hinv
  let D'_m : Fin n → ℕ := fun v ↦ (G_m.neighborSet v).ncard
  let D'' : Fin n → ℕ := depressSeq D'_m p q
  have hD_deg := (mem_simpleRegion_iff.mp hD).1
  have hsum : ∑ i, D'' i = σ := by
    have hs1 := sum_depressSeq D'_m hp1 hq1 hpq2
    have hs2 := hinv.sum_ncard
    have hs3 : ∑ i : Fin n, (G.neighborSet i).ncard = σ + 2 := by
      rw [Finset.sum_congr rfl (fun i _ ↦ mem_realizations_iff.mp hG i), sum_perturbSeq,
        (mem_simpleRegion_iff.mp hD).2.2]
    change ∑ i, D'' i + 2 = ∑ i : Fin n, (G_m.neighborSet i).ncard at hs1
    rw [hs2, hs3] at hs1
    omega
  have heven : Even (∑ i, D'' i) := by
    rw [hsum, ← (mem_simpleRegion_iff.mp hD).2.2]
    exact hD_deg.even_sum
  have hall : ∀ v, (1 ≤ D'' v ∧ D'' v < n) ∧ (c₂ ≤ D'' v ∧ D'' v ≤ c₁) := fun v ↦ by
    by_cases hvR : v ∈ jmsR G p q
    · have hvp : v ≠ p := fun h ↦ hp_notR (h ▸ hvR)
      have hvq : v ≠ q := fun h ↦ hq_notR (h ▸ hvR)
      have hD''_eq : D'' v = D'_m v := by simp [D'', depressSeq_apply, hvp, hvq]
      have hbounds := hinv.ncard_mem_R_bounds v hvR
      have hge1 := (ncard_ge_c2_of_adj_outside_R hD hG hinv.adj_outside_R hvR).1
      have hlt_n : D'_m v < n := by
        have hsub : G_m.neighborSet v ⊆ (Finset.univ.erase v : Set (Fin n)) := fun w hw ↦
          Finset.mem_erase.mpr ⟨(G_m.ne_of_adj hw).symm, Finset.mem_univ w⟩
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin] at hle
        have hv_lt := hD_deg.lt v
        change D'_m v ≤ n - 1 at hle
        omega
      rw [hD''_eq]
      exact ⟨⟨hge1, hlt_n⟩, hbounds⟩
    · have hD''_eq : D'' v = D v := by
        simp only [D'', depressSeq_apply]
        rw [show D'_m v = perturbSeq D p q v from hD'_notR v hvR, perturbSeq_apply]
        omega
      rw [hD''_eq]
      exact ⟨⟨hD_deg.pos v, hD_deg.lt v⟩, (mem_simpleRegion_iff.mp hD).2.1 v⟩
  rw [mem_simpleRegion_iff, isDegreeSeq_iff]
  exact ⟨⟨fun v ↦ (hall v).1, heven⟩, fun v ↦ (hall v).2, hsum⟩

/-- Realization membership along any downward-twist sequence starting from `G`:
`G_m ∈ realizations (perturbSeq (depressSeq (fun v ↦ (G_m.neighborSet v).ncard) p q) p q)`. -/
theorem caseOne_mem_realizations_perturbSeq_depressSeq {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G G_m : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs)
    (hm : IsDownwardTwist G p q G_m) :
    G_m ∈ realizations (perturbSeq
      (depressSeq (fun v ↦ (G_m.neighborSet v).ncard) p q) p q) := by
  have hinv := caseOneInv_of_isDownwardTwist hD hG hnb hno11 hm
  obtain ⟨_, _, _, hp1, hq1, hpq2⟩ := caseOneInv_depressSeq_endpts hD hG hinv
  rw [perturbSeq_depressSeq _ hp1 hq1 hpq2, mem_realizations_iff]
  exact fun _ ↦ rfl

end CaseOneInvariants

/-! ### Termination, neighborhood completeness of `R_0^0`, and hostile configuration -/

section CaseOneTerminal

private noncomputable def crossEdgeCard {n : ℕ} (G' G : SimpleGraph (Fin n)) (p q : Fin n) :
    ℕ := by
  classical
  exact ((refinedR0 G p q ×ˢ refinedRN G p q).filter fun pr ↦ G'.Adj pr.1 pr.2).card

private lemma crossEdgeCard_hingeFlip_lt {n : ℕ} {G G' : SimpleGraph (Fin n)} {p q x z y : Fin n}
    (hx : x ∈ refinedR0 G p q) (hz : z ∈ refinedR0 G p q) (hy : y ∈ refinedRN G p q)
    (hxz : x ≠ z) (hxy : G'.Adj x y) (_hnxz : ¬ G'.Adj x z) :
    crossEdgeCard (hingeFlip G' x y z) G p q < crossEdgeCard G' G p q := by
  classical
  let E' := (refinedR0 G p q ×ˢ refinedRN G p q).filter fun pr ↦ G'.Adj pr.1 pr.2
  let E'' := (refinedR0 G p q ×ˢ refinedRN G p q).filter
    fun pr ↦ (hingeFlip G' x y z).Adj pr.1 pr.2
  have hdisj := disjoint_refinedR0_refinedRN G p q
  have hmem : (x, y) ∈ E' :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  have hsub : E'' = E'.erase (x, y) := by
    ext pr
    simp only [E'', E', Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
      hingeFlip_adj_of_ne G' hxz]
    constructor
    · rintro ⟨⟨ha0, hbN⟩, ⟨hG', hne⟩ | heq⟩
      · refine ⟨fun hpr ↦ hne (by rw [hpr]), ⟨ha0, hbN⟩, hG'⟩
      · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact False.elim (ne_of_disj hdisj hz hbN h.symm)
        · exact False.elim (ne_of_disj hdisj hx hbN h.symm)
    · rintro ⟨hne_pr, ⟨ha0, hbN⟩, hG'⟩
      refine ⟨⟨ha0, hbN⟩, Or.inl ⟨hG', fun hs ↦ ?_⟩⟩
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hne_pr (Prod.ext ha hb)
      · exact ne_of_disj hdisj ha0 hy ha
  change E''.card < E'.card
  rw [hsub, Finset.card_erase_of_mem hmem]
  exact Nat.pred_lt (Finset.card_ne_zero_of_mem hmem)

private lemma exists_terminal_isDownwardTwist {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) :
    ∃ G_m : SimpleGraph (Fin n), IsDownwardTwist G p q G_m ∧
      ∀ x ∈ refinedR0 G p q, ∀ z ∈ refinedR0 G p q, ∀ y ∈ refinedRN G p q,
        x ≠ z → G_m.Adj x y → G_m.Adj x z := by
  have hrec : ∀ k : ℕ, ∀ G' : SimpleGraph (Fin n),
      IsDownwardTwist G p q G' → crossEdgeCard G' G p q = k →
      ∃ G_m : SimpleGraph (Fin n), IsDownwardTwist G p q G_m ∧
        ∀ x ∈ refinedR0 G p q, ∀ z ∈ refinedR0 G p q, ∀ y ∈ refinedRN G p q,
          x ≠ z → G_m.Adj x y → G_m.Adj x z := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro G' hreach hk
      by_cases hterm : ∀ x ∈ refinedR0 G p q, ∀ z ∈ refinedR0 G p q, ∀ y ∈ refinedRN G p q,
          x ≠ z → G'.Adj x y → G'.Adj x z
      · exact ⟨G', hreach, hterm⟩
      · push Not at hterm
        obtain ⟨x, hx, z, hz, y, hy, hxz, hxy, hnxz⟩ := hterm
        have hlt := crossEdgeCard_hingeFlip_lt hx hz hy hxz hxy hnxz
        rw [hk] at hlt
        exact ih (crossEdgeCard (hingeFlip G' x y z) G p q) hlt (hingeFlip G' x y z)
          (IsDownwardTwist.step hreach ⟨x, hx, z, hz, y, hy, hxz, hxy, hnxz, rfl⟩) rfl
  exact hrec (crossEdgeCard G G p q) G IsDownwardTwist.refl rfl

/-- Completeness of `(refinedR0 G p q).erase r` inside `G_m.neighborSet r` for every
`r ∈ caseOneR00 G_m G p q` when `G_m` admits no further downward-twist steps. -/
theorem refinedR0_subset_neighborSet_of_mem_caseOneR00 {n : ℕ} {G G_m : SimpleGraph (Fin n)}
    {p q r : Fin n}
    (hterm : ∀ x ∈ refinedR0 G p q, ∀ z ∈ refinedR0 G p q, ∀ y ∈ refinedRN G p q,
      x ≠ z → G_m.Adj x y → G_m.Adj x z)
    (hr : r ∈ caseOneR00 G_m G p q) :
    ((refinedR0 G p q).erase r : Set (Fin n)) ⊆ G_m.neighborSet r := by
  obtain ⟨hr0, y, hyN, hry⟩ := mem_caseOneR00_iff.mp hr
  intro z hz
  rw [Finset.mem_coe, Finset.mem_erase] at hz
  exact hterm r hr0 z hz.2 y hyN hz.1.symm hry

/-- For a terminal graph `G_m` obtained from `G` by downward twists in Case I (where `refinedRN`
is an independent set in `G`), `(jmsK G p ∪ caseOneR00 G_m G p q, jmsY G p ∪ refinedRN G p q,
caseOneR01 G_m G p q)` is a hostile configuration relative to `(p, q)` in `G_m`. -/
theorem isHostileConfiguration_caseOne_terminal {n : ℕ} {G G_m : SimpleGraph (Fin n)}
    {p q : Fin n} (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs)
    (hRN_indep : G.IsIndepSet (refinedRN G p q : Set (Fin n)))
    (hm : IsDownwardTwist G p q G_m)
    (hterm : ∀ x ∈ refinedR0 G p q, ∀ z ∈ refinedR0 G p q, ∀ y ∈ refinedRN G p q,
      x ≠ z → G_m.Adj x y → G_m.Adj x z) :
    IsHostileConfiguration G_m p q (jmsK G p ∪ caseOneR00 G_m G p q)
      (jmsY G p ∪ refinedRN G p q) (caseOneR01 G_m G p q) := by
  have hout_R0 := isDownwardTwist_adj_outside_R0 hm
  have hout_R := isDownwardTwist_adj_outside_R hm
  have hno7 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 7 p q vs :=
    fun ⟨vs, hvs⟩ ↦ hno11 ⟨vs, hvs.mono (by decide)⟩
  obtain ⟨_, hSY, _, hSR, _, _, _, _, hYR, _, hSK, hKY, hKR, huniv, _, hY_indep, hK_clique,
    hYR_nadj, _⟩ := jms_initial_structure hnb hno7
  have h0N := disjoint_refinedR0_refinedRN G p q
  have h00_R0 := caseOneR00_subset_refinedR0 G_m G p q
  have h01_R0 := caseOneR01_subset_refinedR0 G_m G p q
  have h00_R : caseOneR00 G_m G p q ⊆ jmsR G p q := h00_R0.trans (refinedR0_subset_jmsR G p q)
  have h01_R : caseOneR01 G_m G p q ⊆ jmsR G p q := h01_R0.trans (refinedR0_subset_jmsR G p q)
  have hN_R : refinedRN G p q ⊆ jmsR G p q := refinedRN_subset_jmsR G p q
  have h00_01 := disjoint_caseOneR00_caseOneR01 G_m G p q
  simp only [isHostileConfiguration_iff, ← jmsS_def p q]
  refine ⟨Finset.disjoint_union_right.mpr ⟨hSK, hSR.mono_right h00_R⟩,
    Finset.disjoint_union_right.mpr ⟨hSY, hSR.mono_right hN_R⟩,
    hSR.mono_right h01_R,
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hKY, hKR.mono_right hN_R⟩,
      Finset.disjoint_union_right.mpr ⟨hYR.symm.mono_left h00_R, h0N.mono_left h00_R0⟩⟩,
    Finset.disjoint_union_left.mpr ⟨hKR.mono_right h01_R, h00_01⟩,
    Finset.disjoint_union_left.mpr ⟨hYR.mono_right h01_R, h0N.symm.mono_right h01_R0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hv : v ∈ jmsS p q ∪ jmsK G p ∪ jmsY G p ∪ jmsR G p q := huniv ▸ Finset.mem_univ v
    simp only [Finset.mem_union] at hv
    rcases hv with ((hS | hK) | hY) | hR
    · exact Or.inl (Or.inl (Or.inl hS))
    · exact Or.inl (Or.inl (Or.inr (Or.inl hK)))
    · exact Or.inl (Or.inr (Or.inl hY))
    · rw [jmsR_eq_refinedR0_union_refinedRN, ← caseOneR00_union_caseOneR01 G_m G p q,
        Finset.mem_union, Finset.mem_union] at hR
      rcases hR with (h00 | h01) | hN
      · exact Or.inl (Or.inl (Or.inr (Or.inr h00)))
      · exact Or.inr h01
      · exact Or.inl (Or.inr (Or.inr hN))
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_union] at ha hb
    rcases ha with haK | ha00 <;> rcases hb with hbK | hb00
    · exact (hout_R a b (Or.inl (Finset.disjoint_left.mp hKR haK))).mpr (hK_clique haK hbK hab)
    · have hadj : G.Adj a b :=
        (mem_jmsX_iff.mp ((mem_refinedR0_iff.mp (h00_R0 hb00)).2 haK)).symm
      exact (hout_R a b (Or.inl (Finset.disjoint_left.mp hKR haK))).mpr hadj
    · have hadj : G.Adj a b := mem_jmsX_iff.mp ((mem_refinedR0_iff.mp (h00_R0 ha00)).2 hbK)
      exact (hout_R a b (Or.inr (Finset.disjoint_left.mp hKR hbK))).mpr hadj
    · exact refinedR0_subset_neighborSet_of_mem_caseOneR00 hterm ha00
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab.symm, h00_R0 hb00⟩))
  · intro x hx r hr
    simp only [Finset.mem_union] at hx
    rcases hx with hxK | hx00
    · have hadj : G.Adj x r := (mem_jmsX_iff.mp ((mem_refinedR0_iff.mp (h01_R0 hr)).2 hxK)).symm
      exact (hout_R x r (Or.inl (Finset.disjoint_left.mp hKR hxK))).mpr hadj
    · have hne : r ≠ x := ne_of_disj h00_01.symm hr hx00
      exact refinedR0_subset_neighborSet_of_mem_caseOneR00 hterm hx00
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, h01_R0 hr⟩))
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_union] at ha hb
    rcases ha with haY | haN <;> rcases hb with hbY | hbN
    · rw [hout_R a b (Or.inl (Finset.disjoint_left.mp hYR haY))]
      exact hY_indep haY hbY hab
    · rw [hout_R a b (Or.inl (Finset.disjoint_left.mp hYR haY))]
      exact hYR_nadj a haY b (hN_R hbN)
    · rw [hout_R a b (Or.inr (Finset.disjoint_left.mp hYR hbY)), G.adj_comm]
      exact hYR_nadj b hbY a (hN_R haN)
    · rw [hout_R0 a b (Finset.disjoint_right.mp h0N haN) (Finset.disjoint_right.mp h0N hbN)]
      exact hRN_indep haN hbN hab
  · intro y hy r hr
    simp only [Finset.mem_union] at hy
    rcases hy with hyY | hyN
    · rw [hout_R y r (Or.inl (Finset.disjoint_left.mp hYR hyY))]
      exact hYR_nadj y hyY r (h01_R hr)
    · rw [G_m.adj_comm]
      exact (mem_caseOneR01_iff.mp hr).2 y hyN
  · intro w hw
    have hp_notR : p ∉ jmsR G p q := Finset.disjoint_left.mp hSR (mem_jmsS_iff.mpr (Or.inl rfl))
    have hq_notR : q ∉ jmsR G p q := Finset.disjoint_left.mp hSR (mem_jmsS_iff.mpr (Or.inr rfl))
    rw [hout_R p w (Or.inl hp_notR), hout_R q w (Or.inl hq_notR)] at hw
    exact Finset.mem_union_left _ (mem_jmsK_iff.mpr (Or.inl (mem_jmsX_of_adj_or_adj hnb hw)))

/-- Main Case I theorem: when `D ∈ simpleRegion n σ c₁ c₂`, `G ∈ realizations (perturbSeq D p q)`,
`G.neighborSet p = G.neighborSet q`, `G` has no `11`-witness trail between `p` and `q`, and
`refinedRN G p q` is an independent set in `G`, downward-twist iteration yields a degree sequence
`D'' ∈ simpleRegion n σ c₁ c₂` and a realization `G_m ∈ realizations (perturbSeq D'' p q)`
admitting a hostile configuration `(jmsK G p ∪ caseOneR00 G_m G p q, jmsY G p ∪ refinedRN G p q,
caseOneR01 G_m G p q)`. -/
theorem exists_caseOne_terminal_hostile {n σ c₁ c₂ : ℕ} {D : Fin n → ℕ}
    (hD : D ∈ simpleRegion n σ c₁ c₂) {p q : Fin n} {G : SimpleGraph (Fin n)}
    (hG : G ∈ realizations (perturbSeq D p q))
    (hnb : G.neighborSet p = G.neighborSet q)
    (hno11 : ¬ ∃ vs : List (Fin n), IsWitnessTrail G 11 p q vs)
    (hRN_indep : G.IsIndepSet (refinedRN G p q : Set (Fin n))) :
    ∃ (D'' : Fin n → ℕ) (G_m : SimpleGraph (Fin n)),
      D'' ∈ simpleRegion n σ c₁ c₂ ∧
      G_m ∈ realizations (perturbSeq D'' p q) ∧
      IsHostileConfiguration G_m p q (jmsK G p ∪ caseOneR00 G_m G p q)
        (jmsY G p ∪ refinedRN G p q) (caseOneR01 G_m G p q) := by
  obtain ⟨G_m, hm, hterm⟩ := exists_terminal_isDownwardTwist G p q
  exact ⟨depressSeq (fun v ↦ (G_m.neighborSet v).ncard) p q, G_m,
    caseOne_depressSeq_mem_simpleRegion hD hG hnb hno11 hm,
    caseOne_mem_realizations_perturbSeq_depressSeq hD hG hnb hno11 hm,
    isHostileConfiguration_caseOne_terminal hnb hno11 hRN_indep hm hterm⟩

end CaseOneTerminal

/-! ### Concrete `[Nontrivial]` non-vacuity witness on `Fin 8` -/

section Witnesses

private lemma ncard_neighborSet_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    (r : Fin n → Fin n → Prop) [DecidableRel r] (hr : ∀ v w, G.Adj v w ↔ r v w) (v : Fin n) :
    (G.neighborSet v).ncard = (Finset.univ.filter (r v)).card := by
  rw [show G.neighborSet v = ↑(Finset.univ.filter (r v)) by ext; simp [mem_neighborSet, hr],
    Set.ncard_coe_finset]

private lemma jmsX_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n → Fin n → Prop)
    [DecidableRel r] (hr : ∀ a b, G.Adj a b ↔ r a b) (y : Fin n) :
    jmsX G y = Finset.univ.filter (r y) := by
  ext z; simp [mem_jmsX_iff, hr]

private lemma not_isGraphical_of_subset_sum_gt {n : ℕ} {D : Fin n → ℕ} (B : Finset (Fin n))
    (hsum : B.card * (B.card - 1) + ∑ a ∈ Bᶜ, D a < ∑ b ∈ B, D b) :
    ¬ IsGraphical D := by
  classical
  intro hgr
  obtain ⟨H, hH⟩ := nonempty_realizations_iff_isGraphical.mpr hgr
  rw [mem_realizations_iff] at hH
  let N : Fin n → Finset (Fin n) := fun w ↦ Finset.univ.filter (H.Adj w ·)
  have hcard : ∀ w, (N w).card = D w := fun w ↦ by
    rw [← Set.ncard_coe_finset, show (N w : Set _) = H.neighborSet w by ext; simp [N], hH w]
  have hsplit : ∑ b ∈ B, D b =
      ∑ b ∈ B, (N b ∩ B).card + ∑ b ∈ B, (N b \ B).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hcard b, Finset.card_inter_add_card_sdiff]
  have hinner : ∑ b ∈ B, (N b ∩ B).card ≤ B.card * (B.card - 1) := by
    calc ∑ b ∈ B, (N b ∩ B).card
        ≤ ∑ _ ∈ B, (B.card - 1) := Finset.sum_le_sum fun b hb ↦ by
          have hsub : N b ∩ B ⊆ B.erase b := fun z hz ↦ by
            rw [Finset.mem_inter, Finset.mem_filter] at hz
            have hne : z ≠ b := fun h ↦ H.loopless.irrefl b (h ▸ hz.1.2)
            exact Finset.mem_erase.mpr ⟨hne, hz.2⟩
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_erase_of_mem hb] at hle
      _ = B.card * (B.card - 1) := by simp
  have houter : ∑ b ∈ B, (N b \ B).card ≤ ∑ a ∈ Bᶜ, D a := by
    have hrew : ∀ b ∈ B, (N b \ B).card = ∑ a ∈ Bᶜ, if H.Adj b a then (1 : ℕ) else 0 :=
      fun b _ ↦ by
        have heq : N b \ B = Bᶜ.filter (H.Adj b ·) := by
          ext a; simp [N, and_comm]
        rw [heq, Finset.card_filter]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← hcard a]
    have hsub : B.filter (H.Adj · a) ⊆ N a := fun b hb ↦ by
      rw [Finset.mem_filter] at hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb.2.symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_filter] at hle
    exact hle
  omega

private def caseOneTwistFin8Graph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j : Fin 8 ↦
    (i = 3 ∧ i ≠ j) ∨ (i = 2 ∧ i ≠ j ∧ j ≠ 6 ∧ j ≠ 7) ∨ (i = 4 ∧ (j = 6 ∨ j = 7))

private lemma caseOneTwistFin8Graph_adj {u v : Fin 8} :
    caseOneTwistFin8Graph.Adj u v ↔
      u ≠ v ∧
        (((u = 3 ∧ u ≠ v) ∨ (u = 2 ∧ u ≠ v ∧ v ≠ 6 ∧ v ≠ 7) ∨ (u = 4 ∧ (v = 6 ∨ v = 7))) ∨
         ((v = 3 ∧ v ≠ u) ∨ (v = 2 ∧ v ≠ u ∧ u ≠ 6 ∧ u ≠ 7) ∨ (v = 4 ∧ (u = 6 ∨ u = 7)))) :=
  SimpleGraph.fromRel_adj _ u v

/-- Concrete `[Nontrivial]` Case I witness on `Fin 8` where `D = ![1, 1, 5, 7, 4, 2, 2, 2]` lies
in `simpleRegion 8 24 7 1`, `G = caseOneTwistFin8Graph` realizes `perturbSeq D 0 1` with
`G.neighborSet 0 = G.neighborSet 1`, no `11`-witness trail, `refinedR0 = {4, 5}`,
`refinedRN = {6, 7}` independent, a nontrivial downward twist `(4, 6) ⇒ (4, 5)` executes
yielding `G₁ = hingeFlip G 4 6 5` (`caseOneR00 = {4}`, `caseOneR01 = {5}`, hostile
`({2, 3, 4}, {6, 7}, {5})`), and `exists_caseOne_terminal_hostile` produces `D''` and a
terminal hostile `G_m ≠ G`. -/
theorem caseOne_downwardTwist_fin8_witness :
    Nontrivial (Fin 8) ∧
      ∃ (D : Fin 8 → ℕ) (G G₁ : SimpleGraph (Fin 8)),
        D ∈ simpleRegion 8 24 7 1 ∧
        G ∈ realizations (perturbSeq D 0 1) ∧
        G.neighborSet 0 = G.neighborSet 1 ∧
        (¬ ∃ vs : List (Fin 8), IsWitnessTrail G 11 0 1 vs) ∧
        G.IsIndepSet (refinedRN G 0 1 : Set (Fin 8)) ∧
        (4 : Fin 8) ∈ refinedR0 G 0 1 ∧
        (5 : Fin 8) ∈ refinedR0 G 0 1 ∧
        (6 : Fin 8) ∈ refinedRN G 0 1 ∧
        G.Adj 4 6 ∧ ¬ G.Adj 4 5 ∧
        IsDownwardTwistStep G 0 1 G G₁ ∧
        caseOneR00 G₁ G 0 1 = {4} ∧
        caseOneR01 G₁ G 0 1 = {5} ∧
        IsHostileConfiguration G₁ 0 1 {2, 3, 4} {6, 7} {5} ∧
        ∃ (D'' : Fin 8 → ℕ) (G_m : SimpleGraph (Fin 8)),
          D'' ∈ simpleRegion 8 24 7 1 ∧
          G_m ∈ realizations (perturbSeq D'' 0 1) ∧
          G_m ≠ G ∧
          IsHostileConfiguration G_m 0 1 (jmsK G 0 ∪ caseOneR00 G_m G 0 1)
            (jmsY G 0 ∪ refinedRN G 0 1) (caseOneR01 G_m G 0 1) := by
  let D : Fin 8 → ℕ := ![1, 1, 5, 7, 4, 2, 2, 2]
  have hD : D ∈ simpleRegion 8 24 7 1 := by
    rw [mem_simpleRegion_iff, isDegreeSeq_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> decide, ⟨12, by decide⟩⟩,
      fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hG : caseOneTwistFin8Graph ∈ realizations (perturbSeq D 0 1) := by
    rw [mem_realizations_iff]; intro v
    rw [perturbSeq_apply, ncard_neighborSet_eq_card_filter caseOneTwistFin8Graph _
      fun _ _ ↦ caseOneTwistFin8Graph_adj]
    fin_cases v <;> decide
  have hnb : caseOneTwistFin8Graph.neighborSet 0 = caseOneTwistFin8Graph.neighborSet 1 := by
    ext v; simp only [mem_neighborSet, caseOneTwistFin8Graph_adj]; fin_cases v <;> decide
  have hnot_gr : ¬ IsGraphical D :=
    not_isGraphical_of_subset_sum_gt ({2, 3, 4} : Finset (Fin 8)) (by decide)
  have hno11 : ¬ ∃ vs : List (Fin 8), IsWitnessTrail caseOneTwistFin8Graph 11 0 1 vs :=
    fun ⟨vs, hvs⟩ ↦ hnot_gr (nonempty_realizations_iff_isGraphical.mp
      ⟨_, flipTrail_mem_realizations_of_isWitnessTrail hG hvs⟩)
  have hX_of : ∀ (u : Fin 8) (s : Finset (Fin 8)),
      (∀ v, (caseOneTwistFin8Graph.Adj u v ↔ v ∈ s)) → jmsX caseOneTwistFin8Graph u = s :=
    fun _ _ h ↦ by ext v; simp only [mem_jmsX_iff, h]
  have hX0 : jmsX caseOneTwistFin8Graph 0 = {2, 3} := hX_of 0 {2, 3} fun v ↦ by
    simp only [caseOneTwistFin8Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hX4 : jmsX caseOneTwistFin8Graph 4 = {2, 3, 6, 7} := hX_of 4 {2, 3, 6, 7} fun v ↦ by
    simp only [caseOneTwistFin8Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hX5 : jmsX caseOneTwistFin8Graph 5 = {2, 3} := hX_of 5 {2, 3} fun v ↦ by
    simp only [caseOneTwistFin8Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hX6 : jmsX caseOneTwistFin8Graph 6 = {3, 4} := hX_of 6 {3, 4} fun v ↦ by
    simp only [caseOneTwistFin8Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hX7 : jmsX caseOneTwistFin8Graph 7 = {3, 4} := hX_of 7 {3, 4} fun v ↦ by
    simp only [caseOneTwistFin8Graph_adj, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> decide
  have hY0 : jmsY caseOneTwistFin8Graph 0 = ∅ := by
    ext y; simp only [mem_jmsY_iff, Finset.notMem_empty, iff_false, hX0]
    rw [jmsX_eq_filter caseOneTwistFin8Graph _ (fun _ _ ↦ caseOneTwistFin8Graph_adj) y]
    fin_cases y <;> decide
  have hZ0 : jmsZ caseOneTwistFin8Graph 0 = ∅ := by
    ext z; simp [mem_jmsZ_iff, hY0]
  have hK0 : jmsK caseOneTwistFin8Graph 0 = {2, 3} := by
    rw [jmsK_def, hX0, hZ0]; decide
  have hR01 : ∀ r : Fin 8,
      r ∈ jmsR caseOneTwistFin8Graph 0 1 ↔ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := fun r ↦ by
    simp only [mem_jmsR_iff, mem_jmsS_iff, mem_jmsZ_iff, hX0, hY0, Finset.notMem_empty,
      false_and, exists_false]
    fin_cases r <;> decide
  have hR0_eq : refinedR0 caseOneTwistFin8Graph 0 1 = {4, 5} := by
    ext r; simp only [mem_refinedR0_iff, hR01, hK0, Finset.mem_insert, Finset.mem_singleton]
    rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨
      r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hX4, hX5, hX6, hX7, Fin.isValue, Fin.reduceEq, or_false, or_true,
        or_self, false_and, true_and, iff_false, iff_true] <;>
        decide
  have hRN_eq : refinedRN caseOneTwistFin8Graph 0 1 = {6, 7} := by
    ext r
    simp only [refinedRN_def, Finset.mem_sdiff, hR01, hR0_eq, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases r <;> decide
  have hRN_indep : caseOneTwistFin8Graph.IsIndepSet
      (refinedRN caseOneTwistFin8Graph 0 1 : Set (Fin 8)) := by
    rw [hRN_eq]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [caseOneTwistFin8Graph_adj]; decide
    · rw [caseOneTwistFin8Graph_adj]; decide
    · exact absurd rfl hab
  have h4_R0 : (4 : Fin 8) ∈ refinedR0 caseOneTwistFin8Graph 0 1 := by simp [hR0_eq]
  have h5_R0 : (5 : Fin 8) ∈ refinedR0 caseOneTwistFin8Graph 0 1 := by simp [hR0_eq]
  have h6_RN : (6 : Fin 8) ∈ refinedRN caseOneTwistFin8Graph 0 1 := by simp [hRN_eq]
  have h46 : caseOneTwistFin8Graph.Adj 4 6 := by rw [caseOneTwistFin8Graph_adj]; decide
  have hn45 : ¬ caseOneTwistFin8Graph.Adj 4 5 := by rw [caseOneTwistFin8Graph_adj]; decide
  let G₁ := hingeFlip caseOneTwistFin8Graph 4 6 5
  have hstep1 : IsDownwardTwistStep caseOneTwistFin8Graph 0 1 caseOneTwistFin8Graph G₁ :=
    ⟨4, h4_R0, 5, h5_R0, 6, h6_RN, by decide, h46, hn45, rfl⟩
  have hG₁_adj : ∀ u v : Fin 8, G₁.Adj u v ↔
      (caseOneTwistFin8Graph.Adj u v ∧ s(u, v) ≠ s(4, 6)) ∨ s(u, v) = s(4, 5) :=
    fun u v ↦ hingeFlip_adj_of_ne caseOneTwistFin8Graph (by decide) u v
  have hR00_G₁ : caseOneR00 G₁ caseOneTwistFin8Graph 0 1 = {4} := by
    ext r
    simp only [mem_caseOneR00_iff, hR0_eq, hRN_eq, Finset.mem_insert, Finset.mem_singleton,
      hG₁_adj, caseOneTwistFin8Graph_adj, Sym2.eq_iff]
    fin_cases r <;> decide
  have hR01_G₁ : caseOneR01 G₁ caseOneTwistFin8Graph 0 1 = {5} := by
    rw [caseOneR01_def, hR0_eq, hR00_G₁]; decide
  have hterm_G₁ : ∀ x ∈ refinedR0 caseOneTwistFin8Graph 0 1,
      ∀ z ∈ refinedR0 caseOneTwistFin8Graph 0 1, ∀ y ∈ refinedRN caseOneTwistFin8Graph 0 1,
      x ≠ z → G₁.Adj x y → G₁.Adj x z := by
    intro x hx z hz y hy hxz hxy
    rw [hR0_eq, Finset.mem_insert, Finset.mem_singleton] at hx hz
    rw [hRN_eq, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [hG₁_adj] at hxy ⊢
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxz |
        (simp only [caseOneTwistFin8Graph_adj, Sym2.eq_iff] at hxy ⊢; revert hxy; decide)
  have hhost_G₁ : IsHostileConfiguration G₁ 0 1 {2, 3, 4} {6, 7} {5} := by
    have h := isHostileConfiguration_caseOne_terminal hnb hno11 hRN_indep
      (IsDownwardTwist.step IsDownwardTwist.refl hstep1) hterm_G₁
    rwa [hK0, hR00_G₁, hY0, hRN_eq, hR01_G₁, show ({2, 3} ∪ {4} : Finset (Fin 8)) = {2, 3, 4} by
      decide, show (∅ ∪ {6, 7} : Finset (Fin 8)) = {6, 7} by decide] at h
  obtain ⟨D'', G_m, hD'', hG_m, hhost_m⟩ :=
    exists_caseOne_terminal_hostile hD hG hnb hno11 hRN_indep
  have hne_G : G_m ≠ caseOneTwistFin8Graph := by
    rintro rfl
    have hcon := (isHostileConfiguration_iff _ _ _ _ _ _).mp hhost_m
    have h4_00 : (4 : Fin 8) ∈ caseOneR00 caseOneTwistFin8Graph caseOneTwistFin8Graph 0 1 :=
      mem_caseOneR00_iff.mpr ⟨h4_R0, 6, h6_RN, h46⟩
    have h5_00_or_01 := h5_R0
    rw [← caseOneR00_union_caseOneR01 caseOneTwistFin8Graph caseOneTwistFin8Graph 0 1,
      Finset.mem_union] at h5_00_or_01
    rcases h5_00_or_01 with h5_00 | h5_01
    · exact hn45 (hcon.2.2.2.2.2.2.2.1 (Finset.mem_coe.mpr (Finset.mem_union_right _ h4_00))
        (Finset.mem_coe.mpr (Finset.mem_union_right _ h5_00)) (by decide))
    · exact hn45 (hcon.2.2.2.2.2.2.2.2.1 4 (Finset.mem_union_right _ h4_00) 5 h5_01)
  exact ⟨inferInstance, D, caseOneTwistFin8Graph, G₁, hD, hG, hnb, hno11, hRN_indep,
    h4_R0, h5_R0, h6_RN, h46, hn45, hstep1, hR00_G₁, hR01_G₁, hhost_G₁,
    D'', G_m, hD'', hG_m, hne_G, hhost_m⟩

end Witnesses

end Papers.arxiv_2511_13564
