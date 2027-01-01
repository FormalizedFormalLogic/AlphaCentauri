module

public import AlphaCentauri.ProvabilityLogic.Classification.Lattice.Reflection

/-!
# Classification of provability logics of realizations in a lattice class

The provability logic of `T` relative to `U` for realizations in a lattice class is `𝐆𝐋α X`,
`𝐆𝐋β X`, or `L ∩ 𝐆𝐋β X` for one of six logics `L` between `𝐃` and `𝐒`, where `X` is its trace.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder

universe u

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [𝗜𝚺₁ ⪯ U]
  {C : ArithmeticSentence → Prop} [IsLatticeClass C] {α : Type u}

/-- A provability logic of trace `ω` for realizations in a lattice class is `𝐀` or one of six
logics between `𝐃` and `𝐒`. -/
theorem provabilityLogicRelativeToOn_mem_of_trace (hU : Consistent U)
    (hT : (T.provabilityLogicRelativeToOn U C (α := α)).trace = .univ) :
    T.provabilityLogicRelativeToOn U C (α := α) ∈
      ({𝐀, 𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷, 𝐒} : Set (Logic α)) := by
  by_cases h : T.provabilityLogicRelativeToOn U C (α := α) = 𝐀
  · exact .inl h
  · exact .inr <| provabilityLogicRelativeToOn_mem_of_localReflectionOn_Sigma1
      (provable_localReflectionOn_Sigma1_of_ne_A hT h) hU

/-- The provability logic of `T` relative to `U` for realizations in a lattice class is `𝐆𝐋α X`,
`𝐆𝐋β X`, or `L ∩ 𝐆𝐋β X` for one of six logics `L` between `𝐃` and `𝐒`, where `X` is its trace. -/
theorem provabilityLogicRelativeToOn_classification :
    letI L := T.provabilityLogicRelativeToOn U C (α := α)
    L = 𝐆𝐋α L.trace ∨ ∃ hL : L.traceᶜ.Finite, L = 𝐆𝐋β _ hL ∨
      ∃ L' ∈ ({𝐃, 𝐃𝐑𝚫, 𝐃𝐑𝚺, 𝐃𝐑𝚷, 𝐃𝐑𝚺𝚷, 𝐒} : Set (Logic α)), L = L' ∩ 𝐆𝐋β _ hL := by
  set L := T.provabilityLogicRelativeToOn U C (α := α)
  by_cases hL : L.traceᶜ.Finite
  · by_cases hS : L ⪯ 𝐒
    · obtain ⟨U', hUU', hU', h₁, h₂⟩ :=
        exists_consistent_provabilityLogicRelativeToOn_eq_inter hL (hS.trans inferInstance)
        (fun _ ↦ mem_trace_provabilityLogicRelativeToOn_iff.mp)
        (Logic.weakerThan_GLBeta_trace hL).subset fun _ h ↦
          GL_weakerThan_provabilityLogicRelativeToOn.subset <| Logic.GLBeta.iff_provable_GL.mp h
      have : 𝗜𝚺₁ ⪯ U' := (inferInstance : 𝗜𝚺₁ ⪯ U).trans hUU'
      rcases provabilityLogicRelativeToOn_mem_of_trace hU' <| Set.eq_univ_of_forall fun n ↦
        mem_trace_provabilityLogicRelativeToOn_iff.mpr (h₁ n) with h | h
      · exact .inl <| (h ▸ h₂).trans (Logic.GLAlpha.eq_inter_GLBeta hL).symm
      · exact .inr ⟨hL, .inr ⟨_, h, h₂⟩⟩
    · exact .inr ⟨hL, .inl <| provabilityLogicRelativeToOn_eq_GLBeta hS⟩
  · exact .inl <| provabilityLogicRelativeToOn_eq_GLAlpha hL

end FFL.ProvabilityLogic
