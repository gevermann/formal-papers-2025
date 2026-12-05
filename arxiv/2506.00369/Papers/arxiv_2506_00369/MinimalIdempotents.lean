module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pintu Debnath, Sayan Goswami, Chunlin Liu, "The Interplay between Additive and Multiplicative
Central Sets Theorems", arXiv:2506.00369, https://arxiv.org/abs/2506.00369. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Dynamics.Topological.Recurrence

import Mathlib.Topology.Algebra.Semigroup

/-!
# Return Times, Stone--Čech Preliminaries, and Minimal Idempotents in $\beta \mathbb{N}_+$

This module formalizes the topological-dynamics and Stone--Čech preliminaries from Sections 1–2 of
Pintu Debnath, Sayan Goswami, and Chunlin Liu, *The Interplay between Additive and Multiplicative
Central Sets Theorems* (`arXiv:2506.00369`):

1. **Positive-integer return-time sets**: `Papers.arxiv_2506_00369.returnTimesPos`, defined as
   the preimage under `PNat.val` of `Dynamics.returnTimes` from
   `PaperLib.Dynamics.Topological.Recurrence`, together with monotonicity and intersection APIs.
2. **Additive and multiplicative minimal idempotents on $\mathbb{N}_+$**:
   `Papers.arxiv_2506_00369.addMinimalIdempotents` ($E(K(\beta \mathbb{N}_+, +))$) and
   `Papers.arxiv_2506_00369.mulMinimalIdempotents` ($E(K(\beta \mathbb{N}_+, \cdot))$), together
   with additive/multiplicative IP-set membership
   (`Papers.arxiv_2506_00369.exists_FS_of_addIdempotent`,
   `Papers.arxiv_2506_00369.exists_FP_of_mulIdempotent`).
3. **Lemma 2.1 (`Papers.arxiv_2506_00369.isLeftIdeal_closure_addMinimalIdempotents` and
   `closure_addMinimalIdempotents_inter_mulMinimalIdempotents_nonempty`)**:
   $\overline{E(K(\beta \mathbb{N}_+, +))}$ is a closed left ideal of $(\beta \mathbb{N}_+, \cdot)$,
   so $\overline{E(K(\beta \mathbb{N}_+, +))} \cap E(K(\beta \mathbb{N}_+, \cdot))$ is nonempty,
   and every set in such an ultrafilter is both additively and multiplicatively central.

## Main declarations

- `Papers.arxiv_2506_00369.returnTimesPos`
- `Papers.arxiv_2506_00369.addMinimalIdempotents`,
  `Papers.arxiv_2506_00369.mulMinimalIdempotents`
- `Papers.arxiv_2506_00369.isLeftIdeal_closure_addMinimalIdempotents`
- `Papers.arxiv_2506_00369.closure_addMinimalIdempotents_inter_mulMinimalIdempotents_nonempty`
- `Papers.arxiv_2506_00369.exists_isAddCentral_and_isCentral_of_mem`
- `Papers.arxiv_2506_00369.exists_color_isAddCentral_and_isCentral`

## Source correspondence

- `CST_Add_Mul.tex`:
  - Section 1 (`lines 72–76`): `Papers.arxiv_2506_00369.returnTimesPos`.
  - Section 2 (`lines 192–202`): `Papers.arxiv_2506_00369.addMinimalIdempotents`,
    `Papers.arxiv_2506_00369.mulMinimalIdempotents`,
    `Papers.arxiv_2506_00369.exists_FS_of_addIdempotent`,
    `Papers.arxiv_2506_00369.exists_FP_of_mulIdempotent`.
  - Section 2, Lemma (`lines 204–208`):
    `Papers.arxiv_2506_00369.isLeftIdeal_closure_addMinimalIdempotents`,
    `Papers.arxiv_2506_00369.closure_addMinimalIdempotents_inter_mulMinimalIdempotents_nonempty`.
  - Section 3 (`lines 353–357`):
    `Papers.arxiv_2506_00369.exists_isAddCentral_and_isCentral_of_mem`,
    `Papers.arxiv_2506_00369.exists_color_isAddCentral_and_isCentral`.
-/

@[expose] public section

namespace Papers.arxiv_2506_00369

open Filter Set Topology
open scoped PaperLib.UltrafilterSemigroup

/-! ### 1. Positive-Integer Return Times -/

section ReturnTimes

variable {X : Type*}

/-- The positive-integer return-time set $R(x, U) = \{ n \in \mathbb{N}_+ \mid T^n(x) \in U \}$
of a point $x \in X$ to a subset $U \subseteq X$ under a self-map $T : X \to X$, defined via
`Dynamics.returnTimes`. -/
def returnTimesPos (T : X → X) (x : X) (U : Set X) : Set ℕ+ :=
  PNat.val ⁻¹' Dynamics.returnTimes T x U

/-- Definitional unfolding of `Papers.arxiv_2506_00369.returnTimesPos`. -/
theorem returnTimesPos_def (T : X → X) (x : X) (U : Set X) :
    returnTimesPos T x U = PNat.val ⁻¹' Dynamics.returnTimes T x U := rfl

/-- Membership characterization of `Papers.arxiv_2506_00369.returnTimesPos`. -/
@[simp, grind =]
theorem mem_returnTimesPos_iff {T : X → X} {x : X} {U : Set X} {n : ℕ+} :
    n ∈ returnTimesPos T x U ↔ T^[n] x ∈ U := Iff.rfl

/-- `returnTimesPos` is monotone in the target subset `U`. -/
theorem returnTimesPos_mono {T : X → X} {x : X} {U V : Set X} (hUV : U ⊆ V) :
    returnTimesPos T x U ⊆ returnTimesPos T x V :=
  fun _ hn ↦ hUV hn

/-- `returnTimesPos` commutes with intersection in the target subset. -/
theorem returnTimesPos_inter (T : X → X) (x : X) (U V : Set X) :
    returnTimesPos T x (U ∩ V) = returnTimesPos T x U ∩ returnTimesPos T x V := rfl

end ReturnTimes

/-! ### 2. Minimal Idempotents and IP-Sets in $\beta \mathbb{N}_+$ -/

section MinimalIdempotents

/-- The set $E(K(\beta \mathbb{N}_+, +))$ of additive minimal idempotent ultrafilters on
$\mathbb{N}_+$. -/
def addMinimalIdempotents : Set (Ultrafilter ℕ+) :=
  {q : Ultrafilter ℕ+ | AddSemigroup.IsMinimalIdempotentElem q}

/-- Definitional unfolding of `Papers.arxiv_2506_00369.addMinimalIdempotents`. -/
theorem addMinimalIdempotents_def :
    addMinimalIdempotents = {q : Ultrafilter ℕ+ | AddSemigroup.IsMinimalIdempotentElem q} := rfl

@[simp, grind =]
theorem mem_addMinimalIdempotents_iff {q : Ultrafilter ℕ+} :
    q ∈ addMinimalIdempotents ↔ AddSemigroup.IsMinimalIdempotentElem q := Iff.rfl

/-- Characterization of `addMinimalIdempotents` via `AddSemigroup.minimalIdeal` and `q + q = q`. -/
theorem mem_addMinimalIdempotents_iff_mem_minimalIdeal {q : Ultrafilter ℕ+} :
    q ∈ addMinimalIdempotents ↔
      q ∈ AddSemigroup.minimalIdeal (Ultrafilter ℕ+) ∧ q + q = q :=
  AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal

/-- The set $E(K(\beta \mathbb{N}_+, \cdot))$ of multiplicative minimal idempotent ultrafilters on
$\mathbb{N}_+$. -/
def mulMinimalIdempotents : Set (Ultrafilter ℕ+) :=
  {p : Ultrafilter ℕ+ | Semigroup.IsMinimalIdempotentElem p}

/-- Definitional unfolding of `Papers.arxiv_2506_00369.mulMinimalIdempotents`. -/
theorem mulMinimalIdempotents_def :
    mulMinimalIdempotents = {p : Ultrafilter ℕ+ | Semigroup.IsMinimalIdempotentElem p} := rfl

@[simp, grind =]
theorem mem_mulMinimalIdempotents_iff {p : Ultrafilter ℕ+} :
    p ∈ mulMinimalIdempotents ↔ Semigroup.IsMinimalIdempotentElem p := Iff.rfl

/-- Characterization of `mulMinimalIdempotents` via `Semigroup.minimalIdeal` and `p * p = p`. -/
theorem mem_mulMinimalIdempotents_iff_mem_minimalIdeal {p : Ultrafilter ℕ+} :
    p ∈ mulMinimalIdempotents ↔
      p ∈ Semigroup.minimalIdeal (Ultrafilter ℕ+) ∧ IsIdempotentElem p :=
  Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal

/-- Any member of an additive idempotent ultrafilter on a semigroup `S` contains an `FS`-set. -/
theorem exists_FS_of_addIdempotent {S : Type*} [AddSemigroup S] {p : Ultrafilter S}
    (hp : p + p = p) {A : Set S} (hA : A ∈ p) :
    ∃ a : Stream' S, ∀ m : S, Hindman.FS a m → m ∈ A :=
  Hindman.exists_FS_of_large p hp A hA

/-- Any member of a multiplicative idempotent ultrafilter on a semigroup `S` contains an
`FP`-set. -/
theorem exists_FP_of_mulIdempotent {S : Type*} [Semigroup S] {p : Ultrafilter S}
    (hp : p * p = p) {A : Set S} (hA : A ∈ p) :
    ∃ a : Stream' S, ∀ m : S, Hindman.FP a m → m ∈ A :=
  Hindman.exists_FP_of_large p hp A hA

/-- Nonemptiness of `addMinimalIdempotents`. -/
theorem addMinimalIdempotents_nonempty : addMinimalIdempotents.Nonempty :=
  AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative (S := Ultrafilter ℕ+)

/-- Nonemptiness of `mulMinimalIdempotents`. -/
theorem mulMinimalIdempotents_nonempty : mulMinimalIdempotents.Nonempty :=
  Semigroup.exists_isMinimalIdempotentElem (S := Ultrafilter ℕ+)

private lemma map_mulLeft_add (s : ℕ+) (p₁ p₂ : Ultrafilter ℕ+) :
    (p₁ + p₂).map (s * ·) = p₁.map (s * ·) + p₂.map (s * ·) := by
  refine Ultrafilter.ext fun A ↦ ?_
  change (∀ᶠ x in ↑(p₁ + p₂), s * x ∈ A) ↔
    (∀ᶠ y in ↑(p₁.map (s * ·) + p₂.map (s * ·)), y ∈ A)
  simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map, mul_add]

private lemma isAddSyndeticSet_mul_range (s : ℕ+) :
    Set.IsAddSyndeticSet (Set.range (s * · : ℕ+ → ℕ+)) := by
  rw [Set.isAddSyndeticSet_iff]
  let W : Finset ℕ+ := (Finset.range (s : ℕ)).image fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  refine ⟨W, fun y ↦ ?_⟩
  have hpos : 0 < (s : ℕ) - (y : ℕ) % (s : ℕ) :=
    Nat.sub_pos_of_lt (Nat.mod_lt (y : ℕ) s.pos)
  let t : ℕ+ := ⟨(s : ℕ) - (y : ℕ) % (s : ℕ), hpos⟩
  have hle : (y : ℕ) % (s : ℕ) ≤ (s : ℕ) := (Nat.mod_lt (y : ℕ) s.pos).le
  have ht_mem : t ∈ W := Finset.mem_image.mpr
    ⟨(s : ℕ) - (y : ℕ) % (s : ℕ) - 1, Finset.mem_range.mpr (by omega),
      PNat.coe_inj.mp (by simp only [PNat.mk_coe, t]; omega)⟩
  refine ⟨t, ht_mem, ⟨⟨(y : ℕ) / (s : ℕ) + 1, Nat.succ_pos _⟩, ?_⟩⟩
  apply PNat.coe_inj.mp
  have hdiv : (s : ℕ) * ((y : ℕ) / (s : ℕ)) + (y : ℕ) % (s : ℕ) = (y : ℕ) :=
    Nat.div_add_mod (y : ℕ) (s : ℕ)
  change (s : ℕ) * ((y : ℕ) / (s : ℕ) + 1) = ((s : ℕ) - (y : ℕ) % (s : ℕ)) + (y : ℕ)
  calc (s : ℕ) * ((y : ℕ) / (s : ℕ) + 1)
    _ = (s : ℕ) * ((y : ℕ) / (s : ℕ)) + (s : ℕ) := Nat.mul_succ _ _
    _ = ((s : ℕ) - (y : ℕ) % (s : ℕ)) + ((s : ℕ) * ((y : ℕ) / (s : ℕ)) + (y : ℕ) % (s : ℕ)) := by
        omega
    _ = ((s : ℕ) - (y : ℕ) % (s : ℕ)) + (y : ℕ) := by rw [hdiv]

private lemma mul_pure_mem_addMinimalIdempotents (s : ℕ+) {q : Ultrafilter ℕ+}
    (hq : q ∈ addMinimalIdempotents) :
    (pure s : Ultrafilter ℕ+) * q ∈ addMinimalIdempotents := by
  have hqK : q ∈ AddSemigroup.minimalIdeal (Ultrafilter ℕ+) :=
    (mem_addMinimalIdempotents_iff_mem_minimalIdeal.mp hq).1
  have hqq : q + q = q := (mem_addMinimalIdempotents_iff_mem_minimalIdeal.mp hq).2
  obtain ⟨L₀, hL₀, hqL₀⟩ := AddSemigroup.mem_minimalIdeal_iff.mp hqK
  let φ : Ultrafilter ℕ+ → Ultrafilter ℕ+ := Ultrafilter.map (s * ·)
  have hφ_eq : (pure s : Ultrafilter ℕ+) * q = φ q := Ultrafilter.pure_mul s q
  rw [hφ_eq, mem_addMinimalIdempotents_iff_mem_minimalIdeal]
  refine ⟨?_, ?_⟩
  · let eM := Ultrafilter.multiplicativeHomeomorph ℕ+
    let PφM : Set (Ultrafilter (Multiplicative ℕ+)) :=
      Semigroup.principalLeftIdeal (eM (φ q))
    let Pφ : Set (Ultrafilter ℕ+) := eM ⁻¹' PφM
    obtain ⟨LM, hLMsub, hLM⟩ := Semigroup.exists_isMinimalLeftIdeal_subset
      (Semigroup.isLeftIdeal_principalLeftIdeal (eM (φ q)))
    let L : Set (Ultrafilter ℕ+) := eM ⁻¹' LM
    have hLsub : L ⊆ Pφ := Set.preimage_mono hLMsub
    have hL : AddSemigroup.IsMinimalLeftIdeal (Ultrafilter ℕ+) L :=
      Ultrafilter.isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff.mpr hLM
    let Ss : Set ℕ+ := Set.range (s * · : ℕ+ → ℕ+)
    obtain ⟨z, hzL, hzSs⟩ :=
      (Set.isAddSyndeticSet_iff_forall_isMinimalLeftIdeal_inter_nonempty.mp
        (isAddSyndeticSet_mul_range s)) L hL
    have hzPφ : eM z ∈ PφM := hLsub hzL
    obtain ⟨rM, hrMz⟩ := Semigroup.mem_principalLeftIdeal_iff.mp hzPφ
    let r : Ultrafilter ℕ+ := eM.symm rM
    have hrz : r + φ q = z := by
      apply eM.injective
      rw [Ultrafilter.multiplicativeHomeomorph_map_add]
      change eM (eM.symm rM) * eM (φ q) = eM z
      rw [Homeomorph.apply_symm_apply, hrMz]
    have hφq_Ss : Ss ∈ φ q := Ultrafilter.mem_map.mpr
      (Filter.mem_of_superset Filter.univ_mem fun t _ ↦ ⟨t, rfl⟩)
    have hrSs : Ss ∈ r := by
      have hz' : Ss ∈ r + φ q := hrz ▸ hzSs
      rw [Ultrafilter.mem_add_iff_leftAddPreimageSet] at hz'
      refine Filter.mem_of_superset hz' fun x hx ↦ ?_
      have hx' : (s * ·) ⁻¹' Set.leftAddPreimageSet x Ss ∈ q := Ultrafilter.mem_map.mp hx
      have hq_Ss : (s * ·) ⁻¹' Ss ∈ q := Ultrafilter.mem_map.mp hφq_Ss
      obtain ⟨y, hyx, hySs⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hx' hq_Ss)
      change s * y ∈ Set.leftAddPreimageSet x Ss at hyx
      change s * y ∈ Ss at hySs
      rw [Set.mem_leftAddPreimageSet_iff] at hyx
      rcases hyx with ⟨u, hu⟩
      rcases hySs with ⟨v, hv⟩
      have heq : (s : ℕ) * (u : ℕ) = (x : ℕ) + (s : ℕ) * (v : ℕ) := by
        have hval := congrArg PNat.val hu
        rw [PNat.add_coe, PNat.mul_coe, ← hv, PNat.mul_coe] at hval
        exact hval
      have hle : (v : ℕ) < (u : ℕ) := by
        have hlt : (s : ℕ) * (v : ℕ) < (s : ℕ) * (u : ℕ) := by
          have := x.pos; omega
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨⟨(u : ℕ) - (v : ℕ), Nat.sub_pos_of_lt hle⟩, ?_⟩
      apply PNat.coe_inj.mp
      change (s : ℕ) * ((u : ℕ) - (v : ℕ)) = (x : ℕ)
      rw [Nat.mul_sub_left_distrib]
      omega
    have hinj : Function.Injective (s * · : ℕ+ → ℕ+) := fun a b hab ↦ mul_left_cancel hab
    let r' : Ultrafilter ℕ+ := r.comap hinj hrSs
    have hr'_eq : φ r' = r := by
      refine Ultrafilter.ext fun A ↦ ?_
      rw [Ultrafilter.mem_map, Ultrafilter.mem_comap, Set.image_preimage_eq_inter_range]
      exact ⟨fun h ↦ Filter.mem_of_superset h Set.inter_subset_left,
        fun h ↦ Filter.inter_mem h hrSs⟩
    have hz_eq : z = φ (r' + q) := by
      change z = (r' + q).map (s * ·)
      rw [map_mulLeft_add]
      change z = φ r' + φ q
      rw [hr'_eq, hrz]
    have hr'q_L₀ : r' + q ∈ L₀ := hL₀.add_mem r' hqL₀
    have hL₀M : Semigroup.IsMinimalLeftIdeal (Ultrafilter (Multiplicative ℕ+))
        (eM.symm ⁻¹' L₀) := by
      rw [← Ultrafilter.isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff]
      convert hL₀ using 1
      ext u; simp [eM, Function.comp_def]
    have hL₀_eq : Semigroup.principalLeftIdeal (eM (r' + q)) = eM.symm ⁻¹' L₀ :=
      hL₀M.principalLeftIdeal_eq_of_mem (by simpa [eM, Function.comp_def] using hr'q_L₀)
    obtain ⟨wM, hwM⟩ := Semigroup.mem_principalLeftIdeal_iff.mp
      (hL₀_eq.symm ▸ (by simpa [eM, Function.comp_def] using hqL₀ : eM q ∈ eM.symm ⁻¹' L₀))
    let w : Ultrafilter ℕ+ := eM.symm wM
    have hw : w + (r' + q) = q := by
      apply eM.injective
      rw [Ultrafilter.multiplicativeHomeomorph_map_add]
      change eM (eM.symm wM) * eM (r' + q) = eM q
      rw [Homeomorph.apply_symm_apply, hwM]
    have hφq_L : φ q ∈ L := by
      have h1 : φ q = φ w + z := by
        rw [hz_eq, ← map_mulLeft_add, hw]
      rw [h1]
      exact hL.add_mem (φ w) hzL
    exact hL.subset_minimalIdeal hφq_L
  · rw [← map_mulLeft_add, hqq]

/-- The closure $\overline{E(K(\beta \mathbb{N}_+, +))}$ is closed in `Ultrafilter ℕ+`. -/
theorem isClosed_closure_addMinimalIdempotents :
    IsClosed (closure addMinimalIdempotents) :=
  isClosed_closure

/-- **Lemma 2.1(a)**: $\overline{E(K(\beta \mathbb{N}_+, +))}$ is a closed left ideal of
$(\beta \mathbb{N}_+, \cdot)$. -/
theorem isLeftIdeal_closure_addMinimalIdempotents :
    Semigroup.IsLeftIdeal (Ultrafilter ℕ+) (closure addMinimalIdempotents) := by
  refine ⟨addMinimalIdempotents_nonempty.closure, fun r x hx ↦ ?_⟩
  have hpure_left : ∀ s : ℕ+, (pure s : Ultrafilter ℕ+) * x ∈ closure addMinimalIdempotents :=
    fun s ↦
      ((isClosed_closure.preimage (Ultrafilter.continuous_pure_mul s)).closure_subset_iff.mpr
        fun q hq ↦ subset_closure (mul_pure_mem_addMinimalIdempotents s hq)) hx
  exact ((isClosed_closure.preimage (Ultrafilter.continuous_mul_left x)).closure_subset_iff.mpr
    (by rintro _ ⟨s, rfl⟩; exact hpure_left s)) (denseRange_pure.closure_eq ▸ Set.mem_univ r)

/-- **Lemma 2.1**: the intersection $\overline{E(K(\beta \mathbb{N}_+, +))} \cap
E(K(\beta \mathbb{N}_+, \cdot))$ is nonempty. -/
theorem closure_addMinimalIdempotents_inter_mulMinimalIdempotents_nonempty :
    (closure addMinimalIdempotents ∩ mulMinimalIdempotents).Nonempty := by
  obtain ⟨L, hLsub, hL⟩ := Semigroup.exists_isMinimalLeftIdeal_subset
    isLeftIdeal_closure_addMinimalIdempotents
  obtain ⟨p, hpL, hp_idem⟩ := Semigroup.exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hL
  exact ⟨p, hLsub hpL, Semigroup.isMinimalIdempotentElem_of_mem_isMinimalLeftIdeal hL hpL hp_idem⟩

/-- Any subset `A : Set ℕ+` belonging to an ultrafilter
`p ∈ closure addMinimalIdempotents ∩ mulMinimalIdempotents` is both additively and
multiplicatively central. -/
theorem exists_isAddCentral_and_isCentral_of_mem {p : Ultrafilter ℕ+}
    (hp : p ∈ closure addMinimalIdempotents ∩ mulMinimalIdempotents) {A : Set ℕ+}
    (hAp : A ∈ p) : Set.IsAddCentralSet A ∧ Set.IsCentralSet A := by
  obtain ⟨q, hqA, hq_add⟩ :=
    mem_closure_iff.mp hp.1 {u : Ultrafilter ℕ+ | A ∈ u} (ultrafilter_isOpen_basic A) hAp
  refine ⟨?_, ?_⟩
  · exact (Set.isAddCentralSet_def A).mpr ⟨q, mem_addMinimalIdempotents_iff.mp hq_add, hqA⟩
  · exact (Set.isCentralSet_def A).mpr ⟨p, mem_mulMinimalIdempotents_iff.mp hp.2, hAp⟩

/-- For any finite coloring of $\mathbb{N}_+$, there exists a color class $A \subseteq \mathbb{N}_+$
belonging to a chosen $p \in \overline{E(K(\beta \mathbb{N}_+, +))} \cap
E(K(\beta \mathbb{N}_+, \cdot))$, which is simultaneously additively and multiplicatively
central. -/
theorem exists_color_isAddCentral_and_isCentral {C : Type*} [Finite C] (χ : ℕ+ → C) :
    ∃ (c : C) (p : Ultrafilter ℕ+),
      p ∈ closure addMinimalIdempotents ∩ mulMinimalIdempotents ∧
      χ ⁻¹' {c} ∈ p ∧
      Set.IsAddCentralSet (χ ⁻¹' {c}) ∧ Set.IsCentralSet (χ ⁻¹' {c}) := by
  classical
  have _ : Fintype C := Fintype.ofFinite C
  obtain ⟨p, hp⟩ := closure_addMinimalIdempotents_inter_mulMinimalIdempotents_nonempty
  have hcov : (⋃ c ∈ (Finset.univ : Finset C), χ ⁻¹' {c}) ∈ p := by
    have huniv : (⋃ c ∈ (Finset.univ : Finset C), χ ⁻¹' {c}) = Set.univ := by
      ext n; simp
    rw [huniv]; exact Filter.univ_mem
  obtain ⟨c, _, hcp⟩ := (Ultrafilter.finite_biUnion_mem_iff Finset.univ.finite_toSet).mp hcov
  obtain ⟨hadd, hmul⟩ := exists_isAddCentral_and_isCentral_of_mem hp hcp
  exact ⟨c, p, hp, hcp, hadd, hmul⟩

end MinimalIdempotents

end Papers.arxiv_2506_00369
