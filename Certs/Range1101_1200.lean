import Mathlib.Tactic.IntervalCases
import Certs.N01101
import Certs.N01102
import Certs.N01103
import Certs.N01104
import Certs.N01105
import Certs.N01106
import Certs.N01107
import Certs.N01108
import Certs.N01109
import Certs.N01110
import Certs.N01111
import Certs.N01112
import Certs.N01113
import Certs.N01114
import Certs.N01115
import Certs.N01116
import Certs.N01117
import Certs.N01118
import Certs.N01119
import Certs.N01120
import Certs.N01121
import Certs.N01122
import Certs.N01123
import Certs.N01124
import Certs.N01125
import Certs.N01126
import Certs.N01127
import Certs.N01128
import Certs.N01129
import Certs.N01130
import Certs.N01131
import Certs.N01132
import Certs.N01133
import Certs.N01134
import Certs.N01135
import Certs.N01136
import Certs.N01137
import Certs.N01138
import Certs.N01139
import Certs.N01140
import Certs.N01141
import Certs.N01142
import Certs.N01143
import Certs.N01144
import Certs.N01145
import Certs.N01146
import Certs.N01147
import Certs.N01148
import Certs.N01149
import Certs.N01150
import Certs.N01151
import Certs.N01152
import Certs.N01153
import Certs.N01154
import Certs.N01155
import Certs.N01156
import Certs.N01157
import Certs.N01158
import Certs.N01159
import Certs.N01160
import Certs.N01161
import Certs.N01162
import Certs.N01163
import Certs.N01164
import Certs.N01165
import Certs.N01166
import Certs.N01167
import Certs.N01168
import Certs.N01169
import Certs.N01170
import Certs.N01171
import Certs.N01172
import Certs.N01173
import Certs.N01174
import Certs.N01175
import Certs.N01176
import Certs.N01177
import Certs.N01178
import Certs.N01179
import Certs.N01180
import Certs.N01181
import Certs.N01182
import Certs.N01183
import Certs.N01184
import Certs.N01185
import Certs.N01186
import Certs.N01187
import Certs.N01188
import Certs.N01189
import Certs.N01190
import Certs.N01191
import Certs.N01192
import Certs.N01193
import Certs.N01194
import Certs.N01195
import Certs.N01196
import Certs.N01197
import Certs.N01198
import Certs.N01199
import Certs.N01200

/-! The range `[1101, 1200]`, from the compact certificates. -/

namespace PowerProducts

theorem solution_of_range_1101_1200 :
    ∀ n, 1101 ≤ n → n ≤ 1200 → Nonempty (Solution n) := by
  intro n h1 h2
  interval_cases n
  · exact certified_n_1101
  · exact certified_n_1102
  · exact certified_n_1103
  · exact certified_n_1104
  · exact certified_n_1105
  · exact certified_n_1106
  · exact certified_n_1107
  · exact certified_n_1108
  · exact certified_n_1109
  · exact certified_n_1110
  · exact certified_n_1111
  · exact certified_n_1112
  · exact certified_n_1113
  · exact certified_n_1114
  · exact certified_n_1115
  · exact certified_n_1116
  · exact certified_n_1117
  · exact certified_n_1118
  · exact certified_n_1119
  · exact certified_n_1120
  · exact certified_n_1121
  · exact certified_n_1122
  · exact certified_n_1123
  · exact certified_n_1124
  · exact certified_n_1125
  · exact certified_n_1126
  · exact certified_n_1127
  · exact certified_n_1128
  · exact certified_n_1129
  · exact certified_n_1130
  · exact certified_n_1131
  · exact certified_n_1132
  · exact certified_n_1133
  · exact certified_n_1134
  · exact certified_n_1135
  · exact certified_n_1136
  · exact certified_n_1137
  · exact certified_n_1138
  · exact certified_n_1139
  · exact certified_n_1140
  · exact certified_n_1141
  · exact certified_n_1142
  · exact certified_n_1143
  · exact certified_n_1144
  · exact certified_n_1145
  · exact certified_n_1146
  · exact certified_n_1147
  · exact certified_n_1148
  · exact certified_n_1149
  · exact certified_n_1150
  · exact certified_n_1151
  · exact certified_n_1152
  · exact certified_n_1153
  · exact certified_n_1154
  · exact certified_n_1155
  · exact certified_n_1156
  · exact certified_n_1157
  · exact certified_n_1158
  · exact certified_n_1159
  · exact certified_n_1160
  · exact certified_n_1161
  · exact certified_n_1162
  · exact certified_n_1163
  · exact certified_n_1164
  · exact certified_n_1165
  · exact certified_n_1166
  · exact certified_n_1167
  · exact certified_n_1168
  · exact certified_n_1169
  · exact certified_n_1170
  · exact certified_n_1171
  · exact certified_n_1172
  · exact certified_n_1173
  · exact certified_n_1174
  · exact certified_n_1175
  · exact certified_n_1176
  · exact certified_n_1177
  · exact certified_n_1178
  · exact certified_n_1179
  · exact certified_n_1180
  · exact certified_n_1181
  · exact certified_n_1182
  · exact certified_n_1183
  · exact certified_n_1184
  · exact certified_n_1185
  · exact certified_n_1186
  · exact certified_n_1187
  · exact certified_n_1188
  · exact certified_n_1189
  · exact certified_n_1190
  · exact certified_n_1191
  · exact certified_n_1192
  · exact certified_n_1193
  · exact certified_n_1194
  · exact certified_n_1195
  · exact certified_n_1196
  · exact certified_n_1197
  · exact certified_n_1198
  · exact certified_n_1199
  · exact certified_n_1200

end PowerProducts
