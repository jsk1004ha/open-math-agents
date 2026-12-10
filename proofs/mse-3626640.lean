import OMAStatements.S_mse_3626640
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3626640.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [OMA.S_mse_3626640.IsSolution]
    norm_num [Nat.Coprime]
