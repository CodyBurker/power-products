import Mathlib.Tactic.IntervalCases
import Certs.N02850
import Certs.N02851
import Certs.N02852
import Certs.N02853
import Certs.N02854
import Certs.N02855
import Certs.N02856
import Certs.N02857
import Certs.N02858
import Certs.N02859
import Certs.N02860
import Certs.N02861
import Certs.N02862
import Certs.N02863
import Certs.N02864
import Certs.N02865
import Certs.N02866
import Certs.N02867
import Certs.N02868
import Certs.N02869
import Certs.N02870
import Certs.N02871
import Certs.N02872
import Certs.N02873
import Certs.N02874

/-! The range `[2850, 2874]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_2850_2874 :
    ∀ n, 2850 ≤ n → n ≤ 2874 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_2850
  · exact certified_n_2851
  · exact certified_n_2852
  · exact certified_n_2853
  · exact certified_n_2854
  · exact certified_n_2855
  · exact certified_n_2856
  · exact certified_n_2857
  · exact certified_n_2858
  · exact certified_n_2859
  · exact certified_n_2860
  · exact certified_n_2861
  · exact certified_n_2862
  · exact certified_n_2863
  · exact certified_n_2864
  · exact certified_n_2865
  · exact certified_n_2866
  · exact certified_n_2867
  · exact certified_n_2868
  · exact certified_n_2869
  · exact certified_n_2870
  · exact certified_n_2871
  · exact certified_n_2872
  · exact certified_n_2873
  · exact certified_n_2874

end PowerProducts
