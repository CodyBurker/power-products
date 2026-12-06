import Mathlib.Tactic.IntervalCases
import Certs.N01001
import Certs.N01002
import Certs.N01003
import Certs.N01004
import Certs.N01005
import Certs.N01006
import Certs.N01007
import Certs.N01008
import Certs.N01009
import Certs.N01010
import Certs.N01011
import Certs.N01012
import Certs.N01013
import Certs.N01014
import Certs.N01015
import Certs.N01016
import Certs.N01017
import Certs.N01018
import Certs.N01019
import Certs.N01020
import Certs.N01021
import Certs.N01022
import Certs.N01023
import Certs.N01024
import Certs.N01025
import Certs.N01026
import Certs.N01027
import Certs.N01028
import Certs.N01029
import Certs.N01030
import Certs.N01031
import Certs.N01032
import Certs.N01033
import Certs.N01034
import Certs.N01035
import Certs.N01036
import Certs.N01037
import Certs.N01038
import Certs.N01039
import Certs.N01040
import Certs.N01041
import Certs.N01042
import Certs.N01043
import Certs.N01044
import Certs.N01045
import Certs.N01046
import Certs.N01047
import Certs.N01048
import Certs.N01049
import Certs.N01050
import Certs.N01051
import Certs.N01052
import Certs.N01053
import Certs.N01054
import Certs.N01055
import Certs.N01056
import Certs.N01057
import Certs.N01058
import Certs.N01059
import Certs.N01060
import Certs.N01061
import Certs.N01062
import Certs.N01063
import Certs.N01064
import Certs.N01065
import Certs.N01066
import Certs.N01067
import Certs.N01068
import Certs.N01069
import Certs.N01070
import Certs.N01071
import Certs.N01072
import Certs.N01073
import Certs.N01074
import Certs.N01075
import Certs.N01076
import Certs.N01077
import Certs.N01078
import Certs.N01079
import Certs.N01080
import Certs.N01081
import Certs.N01082
import Certs.N01083
import Certs.N01084
import Certs.N01085
import Certs.N01086
import Certs.N01087
import Certs.N01088
import Certs.N01089
import Certs.N01090
import Certs.N01091
import Certs.N01092
import Certs.N01093
import Certs.N01094
import Certs.N01095
import Certs.N01096
import Certs.N01097
import Certs.N01098
import Certs.N01099
import Certs.N01100

/-! The range `[1001, 1100]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1001_1100 :
    ∀ n, 1001 ≤ n → n ≤ 1100 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1001
  · exact certified_n_1002
  · exact certified_n_1003
  · exact certified_n_1004
  · exact certified_n_1005
  · exact certified_n_1006
  · exact certified_n_1007
  · exact certified_n_1008
  · exact certified_n_1009
  · exact certified_n_1010
  · exact certified_n_1011
  · exact certified_n_1012
  · exact certified_n_1013
  · exact certified_n_1014
  · exact certified_n_1015
  · exact certified_n_1016
  · exact certified_n_1017
  · exact certified_n_1018
  · exact certified_n_1019
  · exact certified_n_1020
  · exact certified_n_1021
  · exact certified_n_1022
  · exact certified_n_1023
  · exact certified_n_1024
  · exact certified_n_1025
  · exact certified_n_1026
  · exact certified_n_1027
  · exact certified_n_1028
  · exact certified_n_1029
  · exact certified_n_1030
  · exact certified_n_1031
  · exact certified_n_1032
  · exact certified_n_1033
  · exact certified_n_1034
  · exact certified_n_1035
  · exact certified_n_1036
  · exact certified_n_1037
  · exact certified_n_1038
  · exact certified_n_1039
  · exact certified_n_1040
  · exact certified_n_1041
  · exact certified_n_1042
  · exact certified_n_1043
  · exact certified_n_1044
  · exact certified_n_1045
  · exact certified_n_1046
  · exact certified_n_1047
  · exact certified_n_1048
  · exact certified_n_1049
  · exact certified_n_1050
  · exact certified_n_1051
  · exact certified_n_1052
  · exact certified_n_1053
  · exact certified_n_1054
  · exact certified_n_1055
  · exact certified_n_1056
  · exact certified_n_1057
  · exact certified_n_1058
  · exact certified_n_1059
  · exact certified_n_1060
  · exact certified_n_1061
  · exact certified_n_1062
  · exact certified_n_1063
  · exact certified_n_1064
  · exact certified_n_1065
  · exact certified_n_1066
  · exact certified_n_1067
  · exact certified_n_1068
  · exact certified_n_1069
  · exact certified_n_1070
  · exact certified_n_1071
  · exact certified_n_1072
  · exact certified_n_1073
  · exact certified_n_1074
  · exact certified_n_1075
  · exact certified_n_1076
  · exact certified_n_1077
  · exact certified_n_1078
  · exact certified_n_1079
  · exact certified_n_1080
  · exact certified_n_1081
  · exact certified_n_1082
  · exact certified_n_1083
  · exact certified_n_1084
  · exact certified_n_1085
  · exact certified_n_1086
  · exact certified_n_1087
  · exact certified_n_1088
  · exact certified_n_1089
  · exact certified_n_1090
  · exact certified_n_1091
  · exact certified_n_1092
  · exact certified_n_1093
  · exact certified_n_1094
  · exact certified_n_1095
  · exact certified_n_1096
  · exact certified_n_1097
  · exact certified_n_1098
  · exact certified_n_1099
  · exact certified_n_1100

end PowerProducts
