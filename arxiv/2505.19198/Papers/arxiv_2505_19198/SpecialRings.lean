module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abuzer Gündüz, Osama A. Naji, Mehmet Özen,
   "New Results On $S-r-$ideals in Commutative Rings", arXiv:2505.19198,
   https://arxiv.org/abs/2505.19198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.AmalgamatedAlgebra.Ideal
public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.Ideal
public import Mathlib.Algebra.Module.Torsion.Free
public import Papers.arxiv_2505_19198.Defs

import Mathlib.Tactic.TFAE

/-!
# $S$-$r$-Ideals in Amalgamated Algebras and Trivial Extensions

This module formalizes Section 3 of Abuzer Gündüz, Osama A. Naji, and Mehmet Özen, *New Results On
$S$-$r$-ideals in Commutative Rings* (`arXiv:2505.19198`), characterizing $S$-$r$-ideals under ring
isomorphisms, in D'Anna–Finocchiaro–Fontana amalgamated algebras $H_1 \bowtie^f J$, and in Nagata
trivial square-zero extensions $H \propto M$. All proofs are carried out in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2505_19198.map_colon_bot_singleton_of_bijective`,
  `Papers.arxiv_2505_19198.map_colon_bot_singleton_ringEquiv`,
  `Papers.arxiv_2505_19198.isSRIdeal_comap_ringEquiv_iff`,
  `Papers.arxiv_2505_19198.isSRIdeal_map_ringEquiv_iff`: preservation of point annihilators
  $f(\mathrm{Ann}(w)) = \mathrm{Ann}(f(w))$ under bijective ring homomorphisms and transport of
  $S$-$r$-ideals across ring equivalences.
- `Papers.arxiv_2505_19198.amalgamatedSubmonoid`,
  `Papers.arxiv_2505_19198.mem_amalgamatedSubmonoid_iff`,
  `Papers.arxiv_2505_19198.mem_amalgamatedSubmonoid_iff_exists`: the lifted multiplicatively
  closed subset $S \bowtie^f J$ of $H_1 \bowtie^f J$ (`f.amalgamatedSubring J`).
- `Papers.arxiv_2505_19198.isSRIdeal_of_amalgamatedFst`,
  `Papers.arxiv_2505_19198.isSRIdeal_of_amalgamatedFst_ringEquiv`,
  `Papers.arxiv_2505_19198.IsSRIdeal.amalgamatedFst`,
  `Papers.arxiv_2505_19198.amalgamatedFst_witness_int_zmod_six`: descent of $S$-$r$-ideals from
  $A \bowtie^f J$ to $A$ when $f$ is bijective, ascent from $A$ to $A \bowtie^f J$ when $f$ is
  surjective, $H_1$ is an integral domain, and $J \subseteq \mathrm{zd}(H_2)$, and concrete
  non-vacuity witness on $\mathbb{Z} \to \mathbb{Z}/6\mathbb{Z}$ along
  $J = 2\mathbb{Z}/6\mathbb{Z}$.
- `Papers.arxiv_2505_19198.trivExtZeroSubmonoid`,
  `Papers.arxiv_2505_19198.trivExtFullSubmonoid`,
  `Papers.arxiv_2505_19198.trivExtIdeal`: the submonoids $S \propto 0$ and $S \propto M$ and the
  split ideal $A \propto M$ in `TrivSqZeroExt H M`.
- `Papers.arxiv_2505_19198.isSRIdeal_trivSqZeroExt_tfae`,
  `Papers.arxiv_2505_19198.isSRIdeal_trivSqZeroExt_tfae_of_iSup_le`,
  `Papers.arxiv_2505_19198.trivSqZeroExt_witness_zmod_four`: three-way equivalence between $A$
  being an $S$-$r$-ideal of $H$, $A \propto M$ being an $(S \propto 0)$-$r$-ideal of $H \propto M$,
  and $A \propto M$ being an $(S \propto M)$-$r$-ideal of $H \propto M$ when $M$ is torsion-free and
  nonzero point annihilators annihilate $M$ (avoiding the degenerate $a = 0$ term
  $(0 :_H \{0\}) = H$ that would force $M = 0$, together with the literal `⨆` specialization), and
  concrete non-domain witness on $H = \mathbb{Z}/4\mathbb{Z}$ and
  $M = (\mathbb{Z}/4\mathbb{Z})/2(\mathbb{Z}/4\mathbb{Z})$.

## Source correspondence

- Section 3:
  - Lemma 3.1 (`\label{isomorphism}`, line 455): `map_colon_bot_singleton_of_bijective`,
    `map_colon_bot_singleton_ringEquiv`, `colon_bot_singleton_apply_eq_bot_iff_of_bijective`,
    `IsSRIdeal.comap_ringEquiv`, `isSRIdeal_comap_ringEquiv_iff`, `IsSRIdeal.map_ringEquiv`,
    `isSRIdeal_map_ringEquiv_iff`.
  - Proposition 3.1 (lines 490–504): `amalgamatedSubmonoid`, `amalgamatedSubmonoid_def`,
    `mem_amalgamatedSubmonoid_iff`, `mem_amalgamatedSubmonoid_iff_exists`,
    `isSRIdeal_of_amalgamatedFst`, `isSRIdeal_of_amalgamatedFst_ringEquiv`,
    `IsSRIdeal.amalgamatedFst`, `amalgamatedFst_witness_int_zmod_six`.
  - Trivial extension setup & Proposition 3.2 (lines 509–527): `trivExtZeroSubmonoid`,
    `trivExtFullSubmonoid`, `trivExtIdeal`, `isSRIdeal_trivSqZeroExt_tfae`,
    `isSRIdeal_trivSqZeroExt_tfae_of_iSup_le`, `isSRIdeal_trivExtZeroSubmonoid_iff`,
    `isSRIdeal_trivExtFullSubmonoid_iff`, `trivSqZeroExt_witness_zmod_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace RingHom
export PaperLib.RingHom
  (amalgamatedSubring amalgamatedFst mem_amalgamatedSubring_iff mkAmalgamated amalgamatedDiag
    exists_mkAmalgamated_eq mkAmalgamated_eq_zero_iff)
end RingHom

namespace Ideal
export PaperLib.Ideal (amalgamatedFst mem_amalgamatedFst_iff)
end Ideal

namespace TrivSqZeroExt
export PaperLib.TrivSqZeroExt (prodIdeal mem_prodIdeal_iff)
end TrivSqZeroExt

namespace Papers.arxiv_2505_19198

/-! ### Isomorphism Transport of Point Annihilators and $S$-$r$-Ideals -/

section IsomorphismTransport

/-- A bijective ring homomorphism $f : H_1 \to H_2$ commutes with point annihilators:
$f((0 :_{H_1} \{w\})) = (0 :_{H_2} \{f(w)\})$ for every $w \in H_1$. -/
theorem map_colon_bot_singleton_of_bijective {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    {f : H₁ →+* H₂} (hf : Function.Bijective f) (w : H₁) :
    ((⊥ : Ideal H₁).colon {w}).map f = (⊥ : Ideal H₂).colon {f w} := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rw [Ideal.mem_comap, mem_colon_bot_singleton_iff]
    rw [mem_colon_bot_singleton_iff] at hx
    rw [← map_mul, hx, map_zero]
  · obtain ⟨x, rfl⟩ := hf.surjective y
    rw [mem_colon_bot_singleton_iff, ← map_mul] at hy
    have hxw : x * w = 0 := hf.injective (hy.trans (map_zero f).symm)
    exact Ideal.mem_map_of_mem f (mem_colon_bot_singleton_iff.mpr hxw)

/-- A ring isomorphism $e : H_1 \simeq+* H_2$ maps the point annihilator $(0 :_{H_1} \{w\})$ onto
$(0 :_{H_2} \{e(w)\})$. -/
theorem map_colon_bot_singleton_ringEquiv {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    (e : H₁ ≃+* H₂) (w : H₁) :
    ((⊥ : Ideal H₁).colon {w}).map e.toRingHom = (⊥ : Ideal H₂).colon {e w} :=
  map_colon_bot_singleton_of_bijective e.bijective w

/-- Under a bijective ring homomorphism $f : H_1 \to H_2$, the point annihilator of $f(w)$ is
trivial if and only if the point annihilator of $w$ is trivial. -/
theorem colon_bot_singleton_apply_eq_bot_iff_of_bijective {H₁ H₂ : Type*} [CommRing H₁]
    [CommRing H₂] {f : H₁ →+* H₂} (hf : Function.Bijective f) {w : H₁} :
    (⊥ : Ideal H₂).colon {f w} = ⊥ ↔ (⊥ : Ideal H₁).colon {w} = ⊥ := by
  rw [← map_colon_bot_singleton_of_bijective hf w]
  refine ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, fun h ↦ by rw [h, Ideal.map_bot]⟩
  have hfx : f x ∈ (⊥ : Ideal H₂) := h ▸ Ideal.mem_map_of_mem f hx
  exact hf.injective ((Ideal.mem_bot.mp hfx).trans (map_zero f).symm)

/-- Pulling back a submonoid $T \subseteq H_2$ and an ideal $B$ of $H_2$ along a ring isomorphism
$e : H_1 \simeq+* H_2$ preserves the $S$-$r$-ideal property. -/
theorem IsSRIdeal.comap_ringEquiv {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂] (e : H₁ ≃+* H₂)
    {T : Submonoid H₂} {B : Ideal H₂} (hB : IsSRIdeal T B) :
    IsSRIdeal (T.comap e) (B.comap e) := by
  obtain ⟨hdisj, t, htT, hwit⟩ := (isSRIdeal_def T B).mp hB
  refine (isSRIdeal_def _ _).mpr ⟨?_, e.symm t, ?_, fun w z hwz hw ↦ ?_⟩
  · exact Set.disjoint_left.mpr fun x hxB hxT ↦ Set.disjoint_left.mp hdisj hxB hxT
  · simp [htT]
  · rw [Ideal.mem_comap, map_mul] at hwz ⊢
    rw [RingEquiv.apply_symm_apply]
    have hew : (⊥ : Ideal H₂).colon {e w} = ⊥ :=
      (colon_bot_singleton_apply_eq_bot_iff_of_bijective (f := e.toRingHom) e.bijective).mpr hw
    exact hwit (e w) (e z) hwz hew

/-- Pulling back along a ring isomorphism $e : H_1 \simeq+* H_2$ preserves and reflects the
$S$-$r$-ideal property. -/
theorem isSRIdeal_comap_ringEquiv_iff {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    (e : H₁ ≃+* H₂) {T : Submonoid H₂} {B : Ideal H₂} :
    IsSRIdeal (T.comap e) (B.comap e) ↔ IsSRIdeal T B := by
  refine ⟨fun h ↦ ?_, IsSRIdeal.comap_ringEquiv e⟩
  have h' := h.comap_ringEquiv e.symm
  have hT : (T.comap e).comap e.symm = T := by
    ext y
    simp
  have hB : (B.comap e).comap e.symm = B := by
    ext y
    rw [Ideal.mem_comap, Ideal.mem_comap, RingEquiv.apply_symm_apply]
  rwa [hT, hB] at h'

/-- Pushing forward a submonoid $S \subseteq H_1$ and an ideal $A$ of $H_1$ along a ring
isomorphism $e : H_1 \simeq+* H_2$ preserves the $S$-$r$-ideal property. -/
theorem IsSRIdeal.map_ringEquiv {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂] (e : H₁ ≃+* H₂)
    {S : Submonoid H₁} {A : Ideal H₁} (hA : IsSRIdeal S A) :
    IsSRIdeal (S.map e) (A.map e.toRingHom) := by
  have hS : S.map e = S.comap e.symm := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hI : A.map e.toRingHom = A.comap e.symm := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · simpa using hx
    · rw [Ideal.mem_comap] at hy
      simpa using Ideal.mem_map_of_mem e.toRingHom hy
  rw [hS, hI]
  exact hA.comap_ringEquiv e.symm

/-- Pushing forward along a ring isomorphism $e : H_1 \simeq+* H_2$ preserves and reflects the
$S$-$r$-ideal property. -/
theorem isSRIdeal_map_ringEquiv_iff {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    (e : H₁ ≃+* H₂) {S : Submonoid H₁} {A : Ideal H₁} :
    IsSRIdeal (S.map e) (A.map e.toRingHom) ↔ IsSRIdeal S A := by
  refine ⟨fun h ↦ ?_, IsSRIdeal.map_ringEquiv e⟩
  have h' := h.comap_ringEquiv e
  have hS : (S.map e).comap e = S := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hI : (A.map e.toRingHom).comap e = A := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ Ideal.mem_map_of_mem e.toRingHom hx)
    rw [Ideal.mem_comap] at hx
    have hle : A.map e.toRingHom ≤ A.comap e.symm :=
      Ideal.map_le_iff_le_comap.mpr fun z hz ↦ by simpa using hz
    simpa using hle hx
  rwa [hS, hI] at h'

end IsomorphismTransport

/-! ### Amalgamated Algebras Along an Ideal -/

section AmalgamatedAlgebras

/-- Given a ring homomorphism $f : H_1 \to H_2$, an ideal $J$ of $H_2$, and a submonoid
$S \subseteq H_1$, `amalgamatedSubmonoid S f J` is the multiplicatively closed subset
$S \bowtie^f J = \{(s, f(s) + j) : s \in S,\, j \in J\}$ of $H_1 \bowtie^f J$
(`f.amalgamatedSubring J`). -/
def amalgamatedSubmonoid {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    (S : Submonoid H₁) (f : H₁ →+* H₂) (J : Ideal H₂) : Submonoid (f.amalgamatedSubring J) :=
  S.comap (f.amalgamatedFst J).toMonoidHom

/-- Definitional unfolding of `amalgamatedSubmonoid`. -/
theorem amalgamatedSubmonoid_def {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    (S : Submonoid H₁) (f : H₁ →+* H₂) (J : Ideal H₂) :
    amalgamatedSubmonoid S f J = S.comap (f.amalgamatedFst J).toMonoidHom :=
  rfl

/-- An element $x \in H_1 \bowtie^f J$ belongs to $S \bowtie^f J$ if and only if its first
coordinate lies in $S$. -/
@[simp, grind =]
theorem mem_amalgamatedSubmonoid_iff {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    {S : Submonoid H₁} {f : H₁ →+* H₂} {J : Ideal H₂} {x : f.amalgamatedSubring J} :
    x ∈ amalgamatedSubmonoid S f J ↔ (x : H₁ × H₂).1 ∈ S :=
  Iff.rfl

/-- Explicit pair characterization of $S \bowtie^f J$: an element $x \in H_1 \bowtie^f J$ belongs
to `amalgamatedSubmonoid S f J` if and only if $(x : H_1 \times H_2) = (s, f(s) + j)$ for some
$s \in S$ and $j \in J$. -/
theorem mem_amalgamatedSubmonoid_iff_exists {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    {S : Submonoid H₁} {f : H₁ →+* H₂} {J : Ideal H₂} {x : f.amalgamatedSubring J} :
    x ∈ amalgamatedSubmonoid S f J ↔
      ∃ s ∈ S, ∃ j ∈ J, (x : H₁ × H₂) = (s, f s + j) := by
  constructor
  · intro hx
    rw [mem_amalgamatedSubmonoid_iff] at hx
    obtain ⟨j, hj, hx2⟩ := RingHom.mem_amalgamatedSubring_iff.mp (SetLike.coe_mem x)
    exact ⟨(x : H₁ × H₂).1, hx, j, hj, Prod.ext rfl hx2⟩
  · rintro ⟨s, hs, j, _, hx⟩
    rw [mem_amalgamatedSubmonoid_iff, hx]
    exact hs

/-- An element constructed via `f.mkAmalgamated J a hj` belongs to $S \bowtie^f J$ if and only if
$a \in S$. -/
theorem mkAmalgamated_mem_amalgamatedSubmonoid_iff {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    {S : Submonoid H₁} {f : H₁ →+* H₂} {J : Ideal H₂} {a : H₁} {j : H₂} (hj : j ∈ J) :
    f.mkAmalgamated J a hj ∈ amalgamatedSubmonoid S f J ↔ a ∈ S :=
  Iff.rfl

/-- A diagonal element `f.amalgamatedDiag J a` belongs to $S \bowtie^f J$ if and only if
$a \in S$. -/
theorem amalgamatedDiag_mem_amalgamatedSubmonoid_iff {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    {S : Submonoid H₁} {f : H₁ →+* H₂} {J : Ideal H₂} {a : H₁} :
    f.amalgamatedDiag J a ∈ amalgamatedSubmonoid S f J ↔ a ∈ S :=
  Iff.rfl

/-- The lifted ideal $A \bowtie^f J$ is disjoint from $S \bowtie^f J$ in $H_1 \bowtie^f J$ if and
only if $A$ is disjoint from $S$ in $H_1$. -/
@[simp]
theorem disjoint_amalgamatedFst_amalgamatedSubmonoid_iff {H₁ H₂ : Type*} [CommRing H₁]
    [CommRing H₂] {S : Submonoid H₁} {f : H₁ →+* H₂} {J : Ideal H₂} {A : Ideal H₁} :
    Disjoint (A.amalgamatedFst f J : Set (f.amalgamatedSubring J)) (amalgamatedSubmonoid S f J) ↔
      Disjoint (A : Set H₁) S := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h a haA haS
    exact h ((Ideal.mem_amalgamatedFst_iff (x := f.amalgamatedDiag J a)).mpr haA)
      (amalgamatedDiag_mem_amalgamatedSubmonoid_iff.mpr haS)
  · intro h x hxA hxS
    exact h (Ideal.mem_amalgamatedFst_iff.mp hxA) (mem_amalgamatedSubmonoid_iff.mp hxS)

/-- If $f : H_1 \to H_2$ is bijective and the lifted ideal $A \bowtie^f J$ is an
$(S \bowtie^f J)$-$r$-ideal of $H_1 \bowtie^f J$, then $A$ is an $S$-$r$-ideal of $H_1$. -/
theorem isSRIdeal_of_amalgamatedFst {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    {f : H₁ →+* H₂} (hf : Function.Bijective f) {J : Ideal H₂} {S : Submonoid H₁} {A : Ideal H₁}
    (hA : IsSRIdeal (amalgamatedSubmonoid S f J) (A.amalgamatedFst f J)) :
    IsSRIdeal S A := by
  obtain ⟨hdisj, s₀, hs₀, hwit⟩ := (isSRIdeal_def _ _).mp hA
  refine (isSRIdeal_def _ _).mpr
    ⟨disjoint_amalgamatedFst_amalgamatedSubmonoid_iff.mp hdisj,
      (s₀ : H₁ × H₂).1, mem_amalgamatedSubmonoid_iff.mp hs₀, fun w z hwz hw ↦ ?_⟩
  let w' : f.amalgamatedSubring J := f.amalgamatedDiag J w
  let z' : f.amalgamatedSubring J := f.amalgamatedDiag J z
  have hw'z' : w' * z' ∈ A.amalgamatedFst f J := by
    rw [Ideal.mem_amalgamatedFst_iff]
    simpa [w', z'] using hwz
  have hw'_col : (⊥ : Ideal (f.amalgamatedSubring J)).colon {w'} = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun u hu ↦ ?_
    rw [mem_colon_bot_singleton_iff] at hu
    obtain ⟨x, j, hj, rfl⟩ := f.exists_mkAmalgamated_eq J u
    have h1 : x * w = 0 := by
      have hfst := congrArg (fun v : f.amalgamatedSubring J ↦ (v : H₁ × H₂).1) hu
      simpa [w'] using hfst
    have hx0 : x = 0 :=
      Ideal.mem_bot.mp (hw ▸ mem_colon_bot_singleton_iff.mpr h1)
    have h2 : (f x + j) * f w = 0 := by
      have hsnd := congrArg (fun v : f.amalgamatedSubring J ↦ (v : H₁ × H₂).2) hu
      simpa [w'] using hsnd
    rw [hx0, map_zero, zero_add] at h2
    have hfw_col : (⊥ : Ideal H₂).colon {f w} = ⊥ :=
      (colon_bot_singleton_apply_eq_bot_iff_of_bijective hf).mpr hw
    have hj0 : j = 0 :=
      Ideal.mem_bot.mp (hfw_col ▸ mem_colon_bot_singleton_iff.mpr h2)
    exact (f.mkAmalgamated_eq_zero_iff J x hj).mpr ⟨hx0, hj0⟩
  have hs₀z' : s₀ * z' ∈ A.amalgamatedFst f J := hwit w' z' hw'z' hw'_col
  rw [Ideal.mem_amalgamatedFst_iff] at hs₀z'
  simpa [z'] using hs₀z'

/-- Specialization of `isSRIdeal_of_amalgamatedFst` to a ring isomorphism $e : H_1 \simeq+* H_2$. -/
theorem isSRIdeal_of_amalgamatedFst_ringEquiv {H₁ H₂ : Type*} [CommRing H₁] [CommRing H₂]
    (e : H₁ ≃+* H₂) {J : Ideal H₂} {S : Submonoid H₁} {A : Ideal H₁}
    (hA : IsSRIdeal (amalgamatedSubmonoid S e.toRingHom J) (A.amalgamatedFst e.toRingHom J)) :
    IsSRIdeal S A :=
  isSRIdeal_of_amalgamatedFst e.bijective hA

/-- If $H_1$ is an integral domain, $f : H_1 \to H_2$ is surjective, $J \subseteq \mathrm{zd}(H_2)$,
and $A$ is an $S$-$r$-ideal of $H_1$, then the lifted ideal $A \bowtie^f J$ is an
$(S \bowtie^f J)$-$r$-ideal of $H_1 \bowtie^f J$. -/
theorem IsSRIdeal.amalgamatedFst {H₁ H₂ : Type*} [CommRing H₁] [IsDomain H₁] [CommRing H₂]
    {f : H₁ →+* H₂} (hf : Function.Surjective f) {J : Ideal H₂}
    (hJ : (J : Set H₂) ⊆ zeroDivisorSet H₂) {S : Submonoid H₁} {A : Ideal H₁}
    (hA : IsSRIdeal S A) :
    IsSRIdeal (amalgamatedSubmonoid S f J) (A.amalgamatedFst f J) := by
  obtain ⟨hdisj, s, hsS, hwit⟩ := (isSRIdeal_def _ _).mp hA
  refine (isSRIdeal_def _ _).mpr
    ⟨disjoint_amalgamatedFst_amalgamatedSubmonoid_iff.mpr hdisj,
      f.amalgamatedDiag J s, amalgamatedDiag_mem_amalgamatedSubmonoid_iff.mpr hsS,
      fun u' z' hu'z' hu'_col ↦ ?_⟩
  obtain ⟨w, j₁, hj₁, rfl⟩ := f.exists_mkAmalgamated_eq J u'
  obtain ⟨z, j₂, hj₂, rfl⟩ := f.exists_mkAmalgamated_eq J z'
  obtain ⟨z₁, hz₁_ne, hz₁j₁⟩ := mem_zeroDivisorSet_iff_exists.mp (hJ hj₁)
  obtain ⟨x₁, hx₁⟩ := hf z₁
  have hx₁_ne : x₁ ≠ 0 := by
    intro hx₁0
    apply hz₁_ne
    rw [← hx₁, hx₁0, map_zero]
  have hw_col : (⊥ : Ideal H₁).colon {w} = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    rw [mem_colon_bot_singleton_iff] at hx
    have hkill : f.amalgamatedDiag J (x₁ * x) * f.mkAmalgamated J w hj₁ = 0 := by
      ext
      · change (x₁ * x) * w = 0
        rw [mul_assoc, hx, mul_zero]
      · change f (x₁ * x) * (f w + j₁) = 0
        rw [map_mul, mul_add, mul_assoc (f x₁) (f x) (f w), ← map_mul f x w, hx, map_zero,
          mul_zero, zero_add, hx₁, mul_right_comm, hz₁j₁, zero_mul]
    have hdiag0 : f.amalgamatedDiag J (x₁ * x) = 0 :=
      Ideal.mem_bot.mp (hu'_col ▸ mem_colon_bot_singleton_iff.mpr hkill)
    have hx₁x : x₁ * x = 0 := by
      simpa using congrArg (f.amalgamatedFst J) hdiag0
    exact (mul_eq_zero.mp hx₁x).resolve_left hx₁_ne
  have hwz : w * z ∈ A := by
    rw [Ideal.mem_amalgamatedFst_iff] at hu'z'
    simpa using hu'z'
  have hsz : s * z ∈ A := hwit w z hwz hw_col
  rw [Ideal.mem_amalgamatedFst_iff]
  simpa using hsz

/-- Concrete intended-domain witness for `IsSRIdeal.amalgamatedFst`: for $H_1 = \mathbb{Z}$,
$H_2 = \mathbb{Z}/6\mathbb{Z}$, the surjective projection $f : \mathbb{Z} \to
\mathbb{Z}/6\mathbb{Z}$, $J = 2\mathbb{Z}/6\mathbb{Z} \subseteq
\mathrm{zd}(\mathbb{Z}/6\mathbb{Z})$, $S = \mathbb{Z}^\times$, and $A = 0$, the lifted amalgamated
ideal $0 \bowtie^f J$ is nonzero and is an $(S \bowtie^f J)$-$r$-ideal of
$\mathbb{Z} \bowtie^f (2\mathbb{Z}/6\mathbb{Z})$. -/
theorem amalgamatedFst_witness_int_zmod_six :
    Function.Surjective (Int.castRingHom (ZMod 6)) ∧
      ((Ideal.span {(2 : ZMod 6)} : Ideal (ZMod 6)) : Set (ZMod 6)) ⊆
        zeroDivisorSet (ZMod 6) ∧
      IsSRIdeal (IsUnit.submonoid ℤ) (⊥ : Ideal ℤ) ∧
      (⊥ : Ideal ℤ).amalgamatedFst (Int.castRingHom (ZMod 6))
          (Ideal.span {(2 : ZMod 6)}) ≠ ⊥ ∧
      IsSRIdeal
        (amalgamatedSubmonoid (IsUnit.submonoid ℤ) (Int.castRingHom (ZMod 6))
          (Ideal.span {(2 : ZMod 6)}))
        ((⊥ : Ideal ℤ).amalgamatedFst (Int.castRingHom (ZMod 6))
          (Ideal.span {(2 : ZMod 6)})) := by
  let f : ℤ →+* ZMod 6 := Int.castRingHom (ZMod 6)
  let J : Ideal (ZMod 6) := Ideal.span {(2 : ZMod 6)}
  have hf : Function.Surjective f := fun y ↦ ⟨y.val, by simp [f]⟩
  have hJ : (J : Set (ZMod 6)) ⊆ zeroDivisorSet (ZMod 6) := by
    intro y hy
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [mem_zeroDivisorSet_iff_exists]
    refine ⟨3, by decide, ?_⟩
    rw [← mul_assoc]
    have h32 : (3 : ZMod 6) * 2 = 0 := by decide
    rw [h32, zero_mul]
  have hSR : IsSRIdeal (IsUnit.submonoid ℤ) (⊥ : Ideal ℤ) := by
    rw [isSRIdeal_iff_nonZeroDivisors]
    refine ⟨Set.disjoint_left.mpr fun x hxA hxS ↦ ?_, 1, Submonoid.one_mem _, fun w z hwz hw ↦ ?_⟩
    · rw [SetLike.mem_coe, Ideal.mem_bot] at hxA
      exact not_isUnit_zero (hxA ▸ hxS)
    · rw [Ideal.mem_bot] at hwz ⊢
      rw [one_mul]
      exact hw.1 z hwz
  have hne_bot : (⊥ : Ideal ℤ).amalgamatedFst f J ≠ ⊥ := by
    intro hbot
    let u : f.amalgamatedSubring J := f.mkAmalgamated J 0 (Ideal.mem_span_singleton_self 2)
    have hu_mem : u ∈ (⊥ : Ideal ℤ).amalgamatedFst f J := by
      rw [Ideal.mem_amalgamatedFst_iff]
      simp [u]
    have hu0 : u = 0 := Ideal.mem_bot.mp (hbot ▸ hu_mem)
    have h20 : (2 : ZMod 6) = 0 :=
      ((f.mkAmalgamated_eq_zero_iff J 0 (Ideal.mem_span_singleton_self 2)).mp hu0).2
    revert h20; decide
  exact ⟨hf, hJ, hSR, hne_bot, hSR.amalgamatedFst hf hJ⟩

end AmalgamatedAlgebras

/-! ### Trivial Square-Zero Extensions $H \propto M$ -/

section TrivialExtensions

variable {H : Type*} [CommRing H]

/-- For a submonoid $S \subseteq H$ and an $(H, H)$-bimodule $M$, `trivExtZeroSubmonoid S M` is the
scalar submonoid $S \propto 0 = \{(s, 0) : s \in S\}$ of `TrivSqZeroExt H M`. -/
def trivExtZeroSubmonoid (S : Submonoid H) (M : Type*) [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] : Submonoid (TrivSqZeroExt H M) :=
  S.map (TrivSqZeroExt.inlHom H M).toMonoidHom

/-- Definitional unfolding of `trivExtZeroSubmonoid`. -/
theorem trivExtZeroSubmonoid_def (S : Submonoid H) (M : Type*) [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] :
    trivExtZeroSubmonoid S M = S.map (TrivSqZeroExt.inlHom H M).toMonoidHom :=
  rfl

/-- An element $x \in H \propto M$ belongs to $S \propto 0$ if and only if $x.\mathrm{fst} \in S$
and $x.\mathrm{snd} = 0$. -/
@[simp, grind =]
theorem mem_trivExtZeroSubmonoid_iff {S : Submonoid H} {M : Type*} [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] {x : TrivSqZeroExt H M} :
    x ∈ trivExtZeroSubmonoid S M ↔ x.fst ∈ S ∧ x.snd = 0 := by
  rw [trivExtZeroSubmonoid_def, Submonoid.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hs, rfl⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨x.fst, hx1, ?_⟩
    ext
    · rfl
    · exact hx2.symm

/-- A scalar element `TrivSqZeroExt.inl r` belongs to $S \propto 0$ if and only if $r \in S$. -/
theorem inl_mem_trivExtZeroSubmonoid_iff {S : Submonoid H} {M : Type*} [AddCommGroup M]
    [Module H M] [Module Hᵐᵒᵖ M] {r : H} :
    (TrivSqZeroExt.inl r : TrivSqZeroExt H M) ∈ trivExtZeroSubmonoid S M ↔ r ∈ S := by
  simp

/-- For a submonoid $S \subseteq H$ and a symmetric $H$-bimodule $M$, `trivExtFullSubmonoid S M` is
the full lifted submonoid $S \propto M = \{(s, m) : s \in S,\, m \in M\}$ of `TrivSqZeroExt H M`. -/
def trivExtFullSubmonoid (S : Submonoid H) (M : Type*) [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] [IsCentralScalar H M] : Submonoid (TrivSqZeroExt H M) :=
  S.comap (TrivSqZeroExt.fstHom H H M).toMonoidHom

/-- Definitional unfolding of `trivExtFullSubmonoid`. -/
theorem trivExtFullSubmonoid_def (S : Submonoid H) (M : Type*) [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] [IsCentralScalar H M] :
    trivExtFullSubmonoid S M = S.comap (TrivSqZeroExt.fstHom H H M).toMonoidHom :=
  rfl

/-- An element $x \in H \propto M$ belongs to $S \propto M$ if and only if
$x.\mathrm{fst} \in S$. -/
@[simp, grind =]
theorem mem_trivExtFullSubmonoid_iff {S : Submonoid H} {M : Type*} [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] [IsCentralScalar H M] {x : TrivSqZeroExt H M} :
    x ∈ trivExtFullSubmonoid S M ↔ x.fst ∈ S :=
  Iff.rfl

/-- The scalar submonoid $S \propto 0$ is contained in $S \propto M$. -/
theorem trivExtZeroSubmonoid_le_trivExtFullSubmonoid (S : Submonoid H) (M : Type*)
    [AddCommGroup M] [Module H M] [Module Hᵐᵒᵖ M] [IsCentralScalar H M] :
    trivExtZeroSubmonoid S M ≤ trivExtFullSubmonoid S M := fun _ hx ↦
  mem_trivExtFullSubmonoid_iff.mpr (mem_trivExtZeroSubmonoid_iff.mp hx).1

/-- For an ideal $A$ of $H$ and a symmetric $H$-bimodule $M$, `trivExtIdeal A M` is the split ideal
$A \propto M = \{(a, m) : a \in A,\, m \in M\}$ of `TrivSqZeroExt H M`. -/
def trivExtIdeal (A : Ideal H) (M : Type*) [AddCommGroup M] [Module H M] [Module Hᵐᵒᵖ M]
    [IsCentralScalar H M] : Ideal (TrivSqZeroExt H M) :=
  TrivSqZeroExt.prodIdeal A ⊤ (fun _ _ _ ↦ Submodule.mem_top)

/-- Definitional unfolding of `trivExtIdeal`. -/
theorem trivExtIdeal_def (A : Ideal H) (M : Type*) [AddCommGroup M] [Module H M] [Module Hᵐᵒᵖ M]
    [IsCentralScalar H M] :
    trivExtIdeal A M = TrivSqZeroExt.prodIdeal A ⊤ (fun _ _ _ ↦ Submodule.mem_top) :=
  rfl

/-- An element $x \in H \propto M$ belongs to $A \propto M$ if and only if
$x.\mathrm{fst} \in A$. -/
@[simp, grind =]
theorem mem_trivExtIdeal_iff {A : Ideal H} {M : Type*} [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] [IsCentralScalar H M] {x : TrivSqZeroExt H M} :
    x ∈ trivExtIdeal A M ↔ x.fst ∈ A := by
  rw [trivExtIdeal_def, TrivSqZeroExt.mem_prodIdeal_iff]
  simp

/-- `trivExtIdeal A M` coincides with the preimage of $A$ along the augmentation projection
`TrivSqZeroExt.fstHom H H M`. -/
theorem trivExtIdeal_eq_comap_fstHom (A : Ideal H) (M : Type*) [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] [IsCentralScalar H M] :
    trivExtIdeal A M = A.comap (TrivSqZeroExt.fstHom H H M).toRingHom := by
  ext x
  simp

/-- The split ideal $A \propto M$ equals the unit ideal of $H \propto M$ if and only if $A = \top$.
-/
@[simp]
theorem trivExtIdeal_eq_top_iff {A : Ideal H} {M : Type*} [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] [IsCentralScalar H M] :
    trivExtIdeal A M = ⊤ ↔ A = ⊤ := by
  simp [Ideal.eq_top_iff_one]

/-- The split ideal $A \propto M$ is disjoint from $S \propto 0$ if and only if $A$ is disjoint
from $S$. -/
@[simp]
theorem disjoint_trivExtIdeal_trivExtZeroSubmonoid_iff {S : Submonoid H} {A : Ideal H}
    {M : Type*} [AddCommGroup M] [Module H M] [Module Hᵐᵒᵖ M] [IsCentralScalar H M] :
    Disjoint (trivExtIdeal A M : Set (TrivSqZeroExt H M)) (trivExtZeroSubmonoid S M) ↔
      Disjoint (A : Set H) S := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h a haA haS
    exact h ((mem_trivExtIdeal_iff (x := TrivSqZeroExt.inl a)).mpr haA)
      (inl_mem_trivExtZeroSubmonoid_iff.mpr haS)
  · intro h x hxA hxS
    exact h (mem_trivExtIdeal_iff.mp hxA) (mem_trivExtZeroSubmonoid_iff.mp hxS).1

/-- The split ideal $A \propto M$ is disjoint from $S \propto M$ if and only if $A$ is disjoint
from $S$. -/
@[simp]
theorem disjoint_trivExtIdeal_trivExtFullSubmonoid_iff {S : Submonoid H} {A : Ideal H}
    {M : Type*} [AddCommGroup M] [Module H M] [Module Hᵐᵒᵖ M] [IsCentralScalar H M] :
    Disjoint (trivExtIdeal A M : Set (TrivSqZeroExt H M)) (trivExtFullSubmonoid S M) ↔
      Disjoint (A : Set H) S := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h a haA haS
    exact h ((mem_trivExtIdeal_iff (x := TrivSqZeroExt.inl a)).mpr haA)
      ((mem_trivExtFullSubmonoid_iff (x := TrivSqZeroExt.inl a)).mpr haS)
  · intro h x hxA hxS
    exact h (mem_trivExtIdeal_iff.mp hxA) (mem_trivExtFullSubmonoid_iff.mp hxS)

/-- If $A$ is disjoint from $S$, $M$ is a torsion-free symmetric $H$-bimodule, and
$(0 :_H \{a\}) \le \mathrm{Ann}_H(M)$ for every nonzero $a \in H$, then the following are
equivalent:
1. $A$ is an $S$-$r$-ideal of $H$;
2. $A \propto M$ is an $(S \propto 0)$-$r$-ideal of $H \propto M$;
3. $A \propto M$ is an $(S \propto M)$-$r$-ideal of $H \propto M$.

Restricting the point-annihilator union to $a \neq 0$ avoids the degenerate $a = 0$ term
$(0 :_H \{0\}) = H$, which would otherwise force $M$ to be a subsingleton. -/
theorem isSRIdeal_trivSqZeroExt_tfae {M : Type*} [AddCommGroup M] [Module H M] [Module Hᵐᵒᵖ M]
    [IsCentralScalar H M] [Module.IsTorsionFree H M] {S : Submonoid H} {A : Ideal H}
    (hAS : Disjoint (A : Set H) S)
    (hAnn : ∀ a : H, a ≠ 0 → (⊥ : Ideal H).colon {a} ≤ Module.annihilator H M) :
    List.TFAE
      [IsSRIdeal S A,
       IsSRIdeal (trivExtZeroSubmonoid S M) (trivExtIdeal A M),
       IsSRIdeal (trivExtFullSubmonoid S M) (trivExtIdeal A M)] := by
  tfae_have 1 → 2 := by
    intro h1
    have : Nontrivial H := h1.nontrivial
    obtain ⟨_, s, hsS, hwit⟩ := (isSRIdeal_def _ _).mp h1
    refine (isSRIdeal_def _ _).mpr
      ⟨disjoint_trivExtIdeal_trivExtZeroSubmonoid_iff.mpr hAS,
        TrivSqZeroExt.inl s, inl_mem_trivExtZeroSubmonoid_iff.mpr hsS,
        fun u v huv hu_col ↦ ?_⟩
    have hw_ne : u.fst ≠ 0 := by
      intro hw0
      have hu_inr : u = TrivSqZeroExt.inr u.snd := by
        ext
        · exact hw0
        · rfl
      rcases eq_or_ne u.snd 0 with hm0 | hm_ne
      · have hu0 : u = 0 := by rw [hu_inr, hm0, TrivSqZeroExt.inr_zero]
        have h1_mem : (1 : TrivSqZeroExt H M) ∈ (⊥ : Ideal (TrivSqZeroExt H M)).colon {u} := by
          rw [mem_colon_bot_singleton_iff, hu0, mul_zero]
        have h10 : (1 : TrivSqZeroExt H M) = 0 := Ideal.mem_bot.mp (hu_col ▸ h1_mem)
        exact one_ne_zero (congrArg TrivSqZeroExt.fst h10)
      · have hu_mem : u ∈ (⊥ : Ideal (TrivSqZeroExt H M)).colon {u} := by
          rw [mem_colon_bot_singleton_iff]
          conv_lhs => rw [hu_inr]
          exact TrivSqZeroExt.inr_mul_inr H u.snd u.snd
        have hu0 : u = 0 := Ideal.mem_bot.mp (hu_col ▸ hu_mem)
        exact hm_ne (congrArg TrivSqZeroExt.snd hu0)
    have hw_col : (⊥ : Ideal H).colon {u.fst} = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
      have hx_ann : x ∈ Module.annihilator H M := hAnn u.fst hw_ne hx
      have hxm : x • u.snd = 0 := Module.mem_annihilator.mp hx_ann u.snd
      have hxw : x * u.fst = 0 := mem_colon_bot_singleton_iff.mp hx
      have hkill : (TrivSqZeroExt.inl x : TrivSqZeroExt H M) * u = 0 := by
        ext
        · simpa using hxw
        · simpa using hxm
      have hinl0 : (TrivSqZeroExt.inl x : TrivSqZeroExt H M) = 0 :=
        Ideal.mem_bot.mp (hu_col ▸ mem_colon_bot_singleton_iff.mpr hkill)
      exact congrArg TrivSqZeroExt.fst hinl0
    have hwz : u.fst * v.fst ∈ A := by
      rw [mem_trivExtIdeal_iff] at huv
      simpa using huv
    have hsz : s * v.fst ∈ A := hwit u.fst v.fst hwz hw_col
    rw [mem_trivExtIdeal_iff]
    simpa using hsz
  tfae_have 2 → 3 := by
    intro h2
    exact h2.mono (trivExtZeroSubmonoid_le_trivExtFullSubmonoid S M)
      (disjoint_trivExtIdeal_trivExtFullSubmonoid_iff.mpr hAS)
  tfae_have 3 → 1 := by
    intro h3
    obtain ⟨_, s₀, hs₀, hwit⟩ := (isSRIdeal_def _ _).mp h3
    refine (isSRIdeal_def _ _).mpr
      ⟨hAS, s₀.fst, mem_trivExtFullSubmonoid_iff.mp hs₀, fun w z hwz hw_col ↦ ?_⟩
    have hw_nzd : w ∈ nonZeroDivisors H := colon_bot_singleton_eq_bot_iff.mp hw_col
    have hw_reg : IsRegular w := by
      have hleft : IsLeftRegular w := fun x y hxy ↦ by
        dsimp only at hxy
        have hsub : w * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
        exact sub_eq_zero.mp (hw_nzd.1 (x - y) hsub)
      exact ⟨hleft, fun x y hxy ↦ hleft (by dsimp only at hxy ⊢; simpa [mul_comm] using hxy)⟩
    have hinl_mul :
        (TrivSqZeroExt.inl w : TrivSqZeroExt H M) * TrivSqZeroExt.inl z ∈ trivExtIdeal A M := by
      rw [mem_trivExtIdeal_iff]
      simpa using hwz
    have hinl_col :
        (⊥ : Ideal (TrivSqZeroExt H M)).colon {(TrivSqZeroExt.inl w : TrivSqZeroExt H M)} = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun u hu ↦ ?_
      rw [mem_colon_bot_singleton_iff] at hu
      have hfst : u.fst * w = 0 := by
        simpa using congrArg TrivSqZeroExt.fst hu
      have hu1 : u.fst = 0 :=
        Ideal.mem_bot.mp (hw_col ▸ mem_colon_bot_singleton_iff.mpr hfst)
      have hsnd : w • u.snd = 0 := by
        have h := congrArg TrivSqZeroExt.snd hu
        simpa [op_smul_eq_smul] using h
      have hu2 : u.snd = 0 := hw_reg.smul_eq_zero_iff_right.mp hsnd
      exact TrivSqZeroExt.ext hu1 hu2
    have hs₀z : s₀ * TrivSqZeroExt.inl z ∈ trivExtIdeal A M :=
      hwit (TrivSqZeroExt.inl w) (TrivSqZeroExt.inl z) hinl_mul hinl_col
    rw [mem_trivExtIdeal_iff] at hs₀z
    simpa using hs₀z
  tfae_finish

/-- Specialization of `isSRIdeal_trivSqZeroExt_tfae` under the unindexed supremum hypothesis
$(\bigsqcup_{a \in H} (0 :_H \{a\})) \le \mathrm{Ann}_H(M)$. -/
theorem isSRIdeal_trivSqZeroExt_tfae_of_iSup_le {M : Type*} [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] [IsCentralScalar H M] [Module.IsTorsionFree H M] {S : Submonoid H}
    {A : Ideal H} (hAS : Disjoint (A : Set H) S)
    (hAnn : (⨆ a : H, (⊥ : Ideal H).colon {a}) ≤ Module.annihilator H M) :
    List.TFAE
      [IsSRIdeal S A,
       IsSRIdeal (trivExtZeroSubmonoid S M) (trivExtIdeal A M),
       IsSRIdeal (trivExtFullSubmonoid S M) (trivExtIdeal A M)] :=
  isSRIdeal_trivSqZeroExt_tfae hAS fun a _ ↦
    (le_iSup (fun b : H ↦ (⊥ : Ideal H).colon {b}) a).trans hAnn

/-- Equivalence between $A$ being an $S$-$r$-ideal of $H$ and $A \propto M$ being an
$(S \propto 0)$-$r$-ideal of $H \propto M$ under the hypotheses of `isSRIdeal_trivSqZeroExt_tfae`.
-/
theorem isSRIdeal_trivExtZeroSubmonoid_iff {M : Type*} [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] [IsCentralScalar H M] [Module.IsTorsionFree H M] {S : Submonoid H}
    {A : Ideal H} (hAS : Disjoint (A : Set H) S)
    (hAnn : ∀ a : H, a ≠ 0 → (⊥ : Ideal H).colon {a} ≤ Module.annihilator H M) :
    IsSRIdeal (trivExtZeroSubmonoid S M) (trivExtIdeal A M) ↔ IsSRIdeal S A :=
  ((isSRIdeal_trivSqZeroExt_tfae hAS hAnn).out 2 1)

/-- Equivalence between $A$ being an $S$-$r$-ideal of $H$ and $A \propto M$ being an
$(S \propto M)$-$r$-ideal of $H \propto M$ under the hypotheses of `isSRIdeal_trivSqZeroExt_tfae`.
-/
theorem isSRIdeal_trivExtFullSubmonoid_iff {M : Type*} [AddCommGroup M] [Module H M]
    [Module Hᵐᵒᵖ M] [IsCentralScalar H M] [Module.IsTorsionFree H M] {S : Submonoid H}
    {A : Ideal H} (hAS : Disjoint (A : Set H) S)
    (hAnn : ∀ a : H, a ≠ 0 → (⊥ : Ideal H).colon {a} ≤ Module.annihilator H M) :
    IsSRIdeal (trivExtFullSubmonoid S M) (trivExtIdeal A M) ↔ IsSRIdeal S A :=
  ((isSRIdeal_trivSqZeroExt_tfae hAS hAnn).out 3 1)

/-- Concrete intended-domain witness for `isSRIdeal_trivSqZeroExt_tfae`: on the non-domain
commutative ring $H = \mathbb{Z}/4\mathbb{Z}$ with nontrivial module
$M = (\mathbb{Z}/4\mathbb{Z}) / 2(\mathbb{Z}/4\mathbb{Z})$, unit submonoid
$S = (\mathbb{Z}/4\mathbb{Z})^\times$, and nonzero ideal $A = 2(\mathbb{Z}/4\mathbb{Z})$, all
hypotheses of `isSRIdeal_trivSqZeroExt_tfae` hold simultaneously and $A \propto M$ is both an
$(S \propto 0)$-$r$-ideal and an $(S \propto M)$-$r$-ideal of $H \propto M$. -/
theorem trivSqZeroExt_witness_zmod_four :
    let A : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    let M := ZMod 4 ⧸ A
    let S : Submonoid (ZMod 4) := IsUnit.submonoid (ZMod 4)
    Nontrivial (ZMod 4) ∧
      ¬ IsDomain (ZMod 4) ∧
      Nontrivial M ∧
      A ≠ ⊥ ∧
      Disjoint (A : Set (ZMod 4)) S ∧
      Module.IsTorsionFree (ZMod 4) M ∧
      (∀ a : ZMod 4, a ≠ 0 → (⊥ : Ideal (ZMod 4)).colon {a} ≤ Module.annihilator (ZMod 4) M) ∧
      IsSRIdeal (trivExtZeroSubmonoid S M) (trivExtIdeal A M) ∧
      IsSRIdeal (trivExtFullSubmonoid S M) (trivExtIdeal A M) := by
  intro A M S
  have hnt4 : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hnot_dom : ¬ IsDomain (ZMod 4) := by
    intro hdom
    have h20 : (2 : ZMod 4) = 0 :=
      hdom.mul_left_cancel_of_ne_zero (by decide : (2 : ZMod 4) ≠ 0)
        (by decide : (2 : ZMod 4) * 2 = 2 * 0)
    revert h20; decide
  have h1notA : (1 : ZMod 4) ∉ A := fun h1 ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
    revert k hk; decide
  have hntM : Nontrivial M :=
    ⟨⟨Ideal.Quotient.mk A 0, Ideal.Quotient.mk A 1, fun h01 ↦
      h1notA (Ideal.Quotient.eq_zero_iff_mem.mp h01.symm)⟩⟩
  have hAne_bot : A ≠ ⊥ := fun hbot ↦ by
    have h2 : (2 : ZMod 4) = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self 2)
    revert h2; decide
  have hAS : Disjoint (A : Set (ZMod 4)) S := Set.disjoint_left.mpr fun x hxA hxS ↦ by
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hxA
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hxS
    clear hxA hxS; revert k v hv; decide
  have hcases : ∀ r : ZMod 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
  have htf : Module.IsTorsionFree (ZMod 4) M := ⟨fun r hr m₁ m₂ hm ↦ by
    rcases hcases r with rfl | rfl | rfl | rfl
    · have h02 : (0 : ZMod 4) = 2 := hr.1 (by decide : (0 : ZMod 4) * 0 = 0 * 2)
      exfalso; revert h02; decide
    · simpa using hm
    · have h02 : (0 : ZMod 4) = 2 := hr.1 (by decide : (2 : ZMod 4) * 0 = 2 * 2)
      exfalso; revert h02; decide
    · simpa [← mul_smul, (by decide : (3 : ZMod 4) * 3 = 1)] using congrArg ((3 : ZMod 4) • ·) hm⟩
  have hAnn :
      ∀ a : ZMod 4, a ≠ 0 → (⊥ : Ideal (ZMod 4)).colon {a} ≤ Module.annihilator (ZMod 4) M := by
    intro a ha x hx
    rw [mem_colon_bot_singleton_iff] at hx
    have hxA : x ∈ A := by
      rcases hcases x with rfl | rfl | rfl | rfl
      · exact A.zero_mem
      · exact False.elim (ha (by simpa using hx))
      · exact Ideal.mem_span_singleton_self 2
      · refine False.elim (ha ?_)
        have h3a : (3 : ZMod 4) * (3 * a) = 0 := by rw [hx, mul_zero]
        rwa [← mul_assoc, (by decide : (3 : ZMod 4) * 3 = 1), one_mul] at h3a
    refine Module.mem_annihilator.mpr fun m ↦ Submodule.Quotient.induction_on A m fun z ↦ ?_
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (A.mul_mem_right z hxA)
  have hSR_A : IsSRIdeal S A := by
    rw [isSRIdeal_iff_nonZeroDivisors]
    refine ⟨hAS, 1, Submonoid.one_mem _, fun w z hwz hw ↦ ?_⟩
    have hu : IsUnit w :=
      (isUZRing_iff_forall_mem_nonZeroDivisors.mp (isUZRing_of_finite (H := ZMod 4))) w hw
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu
    have hvz : v * (w * z) ∈ A := A.mul_mem_left v hwz
    rwa [← mul_assoc, hv, one_mul, ← one_mul z] at hvz
  have htfae := @isSRIdeal_trivSqZeroExt_tfae (ZMod 4) _ M _ _ _ _ htf S A hAS hAnn
  exact ⟨hnt4, hnot_dom, hntM, hAne_bot, hAS, htf, hAnn,
    (htfae.out 1 2).mp hSR_A, (htfae.out 1 3).mp hSR_A⟩

end TrivialExtensions

end Papers.arxiv_2505_19198
